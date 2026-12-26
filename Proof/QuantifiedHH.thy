theory QuantifiedHH imports Uniformization begin

text \<open>The data signature consists of unary constructors. Words are
written outside in. A local rule head is anchored at the generic parameter x,
a call at the shared existential y (or F x).\<close>
type_synonym pathQ = "nat list"
datatype matrixQ = Win | Test nat pathQ | JoinQ matrixQ matrixQ
 | ChoiceQ matrixQ matrixQ | RuleQ nat pathQ matrixQ matrixQ
type_synonym rulesQ = "(nat * pathQ * matrixQ) set"
abbreviation AssumeQ where "AssumeQ p v g == RuleQ p v Win g"

inductive holdsQ :: "rulesQ => matrixQ => pathQ => bool" where
 winQ: "holdsQ A Win w"
| testQ: "(p,u@w,b):A ==> holdsQ A b w ==> holdsQ A (Test p u) w"
| joinQ: "holdsQ A g w ==> holdsQ A h w ==> holdsQ A (JoinQ g h) w"
| leftQ: "holdsQ A g w ==> holdsQ A (ChoiceQ g h) w"
| rightQ: "holdsQ A h w ==> holdsQ A (ChoiceQ g h) w"
| ruleQ: "holdsQ (insert (p,v,b) A) g w ==> holdsQ A (RuleQ p v b g) w"

lemma growQ: "holdsQ A g w ==> A <= B ==> holdsQ B g w"
proof (induction arbitrary:B rule:holdsQ.induct)
 case testQ show ?case by (rule holdsQ.testQ[OF subsetD[OF testQ.prems testQ.hyps(1)] testQ.IH[OF testQ.prems]])
next
 case ruleQ show ?case by (rule holdsQ.ruleQ[OF ruleQ.IH[OF insert_mono[OF ruleQ.prems]]])
qed (blast intro:holdsQ.winQ holdsQ.joinQ holdsQ.leftQ holdsQ.rightQ)+


fun pathT :: "(nat=>nat) => pathQ => qt => qt" where
 "pathT f [] x=x"
| "pathT f (i#is) x=symb (f i) \<bullet> pathT f is x"
lemma path_append: "pathT f (u@v) x=pathT f u (pathT f v x)"
 by (induction u) simp_all
lemma path_inj: "inj f ==> (pathT f u (symb i)=pathT f v (symb i)) = (u=v)"
proof -
 assume h:"inj f"
 show ?thesis
 proof (induction u arbitrary:v)
  case Nil show ?case by (cases v; simp)
 next
  case Cons then show ?case by (cases v; simp add:inj_eq[OF h])
 qed
qed
definition suffixQ where
 "suffixQ f i y = (SOME w. y=pathT f w (symb i))"
lemma cancelQ:
 assumes j:"inj f" and eq:"pathT f u y=pathT f v (symb i)"
 shows "v=u@suffixQ f i y"
proof -
 have "EX w. y=pathT f w (symb i)" using eq
 proof (induction u arbitrary:v)
  case Nil then show ?case by auto
 next
  case Cons then show ?case by (cases v; auto)
 qed
 then have h:"y=pathT f (suffixQ f i y) (symb i)" unfolding suffixQ_def by (rule someI_ex)
 show ?thesis using eq h by (metis path_inj[OF j] path_append)
qed

abbreviation tagQ :: "nat=>nat=>nat" where "tagQ i n == 7+3*(2^i*(2*n+1))"
abbreviation conQ where "conQ == tagQ 3"
abbreviation relQ where "relQ == tagQ 2"
abbreviation atomQ where "atomQ p v x == symb (relQ p) \<bullet> pathT conQ v x"
fun bodyQ where
 "bodyQ Win x y=symb 2"
| "bodyQ (Test p u) x y=atomQ p u y"
| "bodyQ (JoinQ g h) x y=conjF (bodyQ g x y) (bodyQ h x y)"
| "bodyQ (ChoiceQ g h) x y=disjF (bodyQ g x y) (bodyQ h x y)"
| "bodyQ (RuleQ p v b g) x y=impF (impF (bodyQ b x y) (atomQ p v x)) (bodyQ g x y)"

lemma rel_tags[simp]:
 "relQ p ~= 5+3*i" "relQ p ~= 6+3*i" "5+3*i ~= relQ p" "6+3*i ~= relQ p"
 by (simp; presburger)+
lemma rel_atom: "atomicF (symb (relQ p) \<bullet> t)"
 unfolding atomicF_def by (auto; presburger)
lemma con_inj: "inj conQ" by (auto simp:inj_def)
fun clauseQ where
 "clauseQ x y (p,v,b)=impF (bodyQ b x y) (atomQ p v x)"
definition goodQ where
 "goodQ i y A P = (ALL a:P. a:clauseQ (symb i) y ` A |
  (EX p v b. a=atomQ p v (symb i) & (p,v,b):A & holdsQ A b (suffixQ conQ i y)))"

lemma grow_good:
 "goodQ i y A P ==> goodQ i y (insert r A) (insert (clauseQ (symb i) y r) P)"
 unfolding goodQ_def image_insert using growQ[OF _ subset_insertI[of A r]] by blast
lemma goodL:
 "goodQ i y A P ==> impF a b:P ==> EX p v g. (p,v,g):A & a=bodyQ g (symb i) y & b=atomQ p v (symb i)"
 unfolding goodQ_def by (drule bspec,assumption,auto;blast)
lemma goodN:
 "goodQ i y A P ==> symb 0:P ==> False"
 "goodQ i y A P ==> conjF a b:P ==> False"
 "goodQ i y A P ==> disjF a b:P ==> False"
 "goodQ i y A P ==> allF k a:P ==> False"
 "goodQ i y A P ==> exF k a:P ==> False"
 unfolding goodQ_def by (drule bspec,assumption,auto;presburger)+
lemma goodAx:
 assumes h:"goodQ i y A P" "a:P" "atomicF a" "a=bodyQ g (symb i) y"
 shows "holdsQ A g (suffixQ conQ i y)"
proof -
 obtain p v b where e:"a=atomQ p v (symb i)" "(p,v,b):A" "holdsQ A b (suffixQ conQ i y)"
  using h(1)[unfolded goodQ_def,rule_format,OF h(2)] h(3) by auto
 show ?thesis
 proof (cases g)
  case (Test q u)
  have k:"atomQ q u y=atomQ p v (symb i)" using h(4) e(1) Test by simp
  have a:"pathT conQ u y=pathT conQ v (symb i)" using k by (simp only:one_eq)
  have "q=p" using k by simp
  then show ?thesis unfolding Test using e(2,3) cancelQ[OF con_inj a] by (blast intro:holdsQ.testQ)
 qed (use h(4) e(1) in auto)
qed

context signatureHH begin

lemma reflectQ:
 "LJ P a ==> goodQ i y A P ==> a=bodyQ g (symb i) y ==> holdsQ A g (suffixQ conQ i y)"
proof (induction arbitrary:A g rule:seq.induct)
 case ax then show ?case by (blast intro:goodAx)
next
 case (il x a b P)
 obtain p v h where e:"(p,v,h):A" "a=bodyQ h (symb i) y" "b=atomQ p v (symb i)"
  using goodL[OF il.prems(1) il.hyps(2)] by blast
 have d:"holdsQ A h (suffixQ conQ i y)" by (rule il.IH(1)[OF il.prems(1) e(2)])
 have "goodQ i y A (insert b P)" using il.prems(1) d e unfolding goodQ_def by blast
 then show ?case by (rule il.IH(2)[OF _ il.prems(2)])
next
 case (ir a P b)
 show ?case
 proof (cases g)
  case (RuleQ p v h q)
  have m:"goodQ i y (insert (p,v,h) A) (insert (clauseQ (symb i) y (p,v,h)) P)"
   by (rule grow_good[OF ir.prems(1)])
  have a:"a=clauseQ (symb i) y (p,v,h)" and b:"b=bodyQ q (symb i) y"
   using RuleQ ir.prems(2) by auto
  show ?thesis unfolding RuleQ by (rule holdsQ.ruleQ,rule ir.IH[OF _ b],unfold a,rule m)
 qed (use ir.prems in auto)
next
 case tt have "g=Win" using tt.prems(2)[symmetric] by (cases g; simp_all)
 then show ?case by (simp add:holdsQ.winQ)
next
 case cr then show ?case by (cases g; auto intro:holdsQ.joinQ)
next
 case dl then show ?case by (cases g; auto intro:holdsQ.leftQ)
next
 case dr then show ?case by (cases g; auto intro:holdsQ.rightQ)
next
 case ar then show ?case by (cases g; auto;presburger)
next
 case er then show ?case by (cases g; auto;presburger)
qed (auto dest:goodN)
lemma readQ:
 "LJ {} (bodyQ g (symb i) y) ==> holdsQ {} g (suffixQ conQ i y)"
 by (erule reflectQ[OF _ _ refl],simp add:goodQ_def)

lemma writeQ:
 "holdsQ A g w ==> U (clauseQ x (pathT conQ w x) ` A) (bodyQ g x (pathT conQ w x))"
proof (induction rule:holdsQ.induct)
 case (testQ p u w b A)
 have e:"clauseQ x (pathT conQ w x) (p,u@w,b):clauseQ x (pathT conQ w x) ` A"
  by (rule imageI[OF testQ.hyps(1)])
 show ?case unfolding bodyQ.simps
  by (rule uil[OF e[unfolded clauseQ.simps path_append] testQ.IH],rule seq.ax,rule rel_atom,simp)
next
 case ruleQ show ?case unfolding bodyQ.simps by (rule seq.ir,use ruleQ.IH in simp)
qed (auto intro:seq.tt seq.cr seq.dl seq.dr)
end


section \<open>Two quantifier prefixes over a shared matrix\<close>

fun rawPath :: "(nat=>nat) => pathQ => dB => dB" where
 "rawPath f [] x=x"
| "rawPath f (i#is) x=Var (f i) \<degree> rawPath f is x"
abbreviation rawAtom where
 "rawAtom n p u x == Var (n+relQ p) \<degree> rawPath (\<lambda>j. n+conQ j) u x"
fun rawBody :: "nat => matrixQ => dB => dB => dB" where
 "rawBody n Win x y=Var (n+2)"
| "rawBody n (Test p u) x y=rawAtom n p u y"
| "rawBody n (JoinQ g h) x y=Var (n+3) \<degree> rawBody n g x y \<degree> rawBody n h x y"
| "rawBody n (ChoiceQ g h) x y=Var (n+4) \<degree> rawBody n g x y \<degree> rawBody n h x y"
| "rawBody n (RuleQ p v b g) x y=Var (n+1) \<degree> (Var (n+1) \<degree> rawBody n b x y \<degree> rawAtom n p v x) \<degree> rawBody n g x y"

lemma raw_sub:
 "k<=n ==> (rawPath (\<lambda>j. Suc n+f j) u x)[t/k]=rawPath (\<lambda>j. n+f j) u (x[t/k])"
 by (induction u) (simp_all add:subst_Var)
lemma body_sub:
 "k<=n ==> (rawBody (Suc n) g x y)[t/k]=rawBody n g (x[t/k]) (y[t/k])"
proof -
 assume k:"k<=n"
 have h:"(rawPath (\<lambda>j. Suc n+conQ j) v a)[t/k]=rawPath (\<lambda>j. n+conQ j) v (a[t/k])" for v a
  by (rule raw_sub[OF k])
 show ?thesis using k by (induction g; simp only:rawBody.simps subst_App h; simp add:subst_Var)
qed
lemma bs1: "(rawBody 2 g x y)[t/Suc 0]=rawBody 1 g (x[t/Suc 0]) (y[t/Suc 0])"
 using body_sub[where n="Suc 0" and k="Suc 0" and x=x and y=y and g=g and t=t] by (simp add:numeral_2_eq_2)
lemmas bs0 = body_sub[where n=0 and k=0,simplified]
lemma abs_conv: "(abs_qt a=abs_qt b) = (a \<simeq> b)"
 using Quotient_rel[OF Quotient_qt,of a b] by simp
lemma qbeta: "abs_qt (D b) \<bullet> abs_qt t = abs_qt (b[t/0])"
 unfolding qa.abs_eq abs_conv by (rule cv_step,rule beta_in,rule beta.beta)
lemma abs_path: "abs_qt (rawPath f u t)=pathT f u (abs_qt t)"
 by (induction u) (simp_all add:qa.abs_eq[symmetric] symb.abs_eq[symmetric])
lemma abs_body: "abs_qt (rawBody 0 g x y)=bodyQ g (abs_qt x) (abs_qt y)"
 by (induction g) (simp_all add:qa.abs_eq[symmetric] symb.abs_eq[symmetric] abs_path)

datatype prefixQ = FirstQ | HigherQ
abbreviation dataQ where "dataQ == Atom 1"
abbreviation funcQ where "funcQ == Arr dataQ dataQ"
fun matrixD where
 "matrixD FirstQ g=rawBody 2 g (Var 1) (Var 0)"
| "matrixD HigherQ g=rawBody 2 g (Var 0) (Var 1 \<degree> Var 0)"
fun innerTag where "innerTag FirstQ=(6::nat)" | "innerTag HigherQ=5"
definition binderQ where
 "binderQ m g=abs_qt (D (Var (Suc (innerTag m)) \<degree> D (matrixD m g)))"
fun formulaQ where
 "formulaQ FirstQ g=allF 0 (binderQ FirstQ g)"
| "formulaQ HigherQ g=exF 1 (binderQ HigherQ g)"
lemma beta_first:
 "EX b. binderQ FirstQ g \<bullet> x=exF 0 b & (ALL y. b \<bullet> y=bodyQ g x y)"
proof -
 obtain a where x:"x=abs_qt a" using Quotient_abs_rep[OF Quotient_qt,of x] by metis
 show ?thesis unfolding x binderQ_def
 proof (rule exI[where x="abs_qt (D (rawBody 1 g (lift a 0) (Var 0)))"],rule conjI)
  show "abs_qt (D (Var (Suc (innerTag FirstQ)) \<degree> D (matrixD FirstQ g))) \<bullet> abs_qt a =
    exF 0 (abs_qt (D (rawBody 1 g (lift a 0) (Var 0))))"
   by (simp only:qbeta, simp add:bs1 subst_Var qa.abs_eq symb.abs_eq)
  show "ALL y. abs_qt (D (rawBody 1 g (lift a 0) (Var 0))) \<bullet> y=bodyQ g (abs_qt a) y"
   apply (rule allI)
   subgoal for y
    apply (subst (1 2) Quotient_abs_rep[OF Quotient_qt,of y,symmetric])
    by (simp only:qbeta, simp add:bs0 subst_Var abs_body qa.abs_eq)
   done
 qed
qed
lemma beta_higher:
 "EX b. binderQ HigherQ g \<bullet> x=allF 0 b & (ALL y. b \<bullet> y=bodyQ g y (x \<bullet> y))"
proof -
 obtain a where x:"x=abs_qt a" using Quotient_abs_rep[OF Quotient_qt,of x] by metis
 show ?thesis unfolding x binderQ_def
 proof (rule exI[where x="abs_qt (D (rawBody 1 g (Var 0) (lift a 0 \<degree> Var 0)))"],rule conjI)
  show "abs_qt (D (Var (Suc (innerTag HigherQ)) \<degree> D (matrixD HigherQ g))) \<bullet> abs_qt a =
    allF 0 (abs_qt (D (rawBody 1 g (Var 0) (lift a 0 \<degree> Var 0))))"
   by (simp only:qbeta, simp add:bs1 subst_Var qa.abs_eq symb.abs_eq)
  show "ALL y. abs_qt (D (rawBody 1 g (Var 0) (lift a 0 \<degree> Var 0))) \<bullet> y=bodyQ g y (abs_qt a \<bullet> y)"
   apply (rule allI)
   subgoal for y
    apply (subst (1 2 3) Quotient_abs_rep[OF Quotient_qt,of y,symmetric])
    by (simp only:qbeta, simp add:bs0 subst_Var abs_body qa.abs_eq)
   done
 qed
qed

definition lambdaPath where "lambdaPath f w = D (rawPath (\<lambda>j. Suc (f j)) w (Var 0))"
lemma lambda_app:
 "abs_qt (lambdaPath f w) \<bullet> x=pathT f w x"
proof -
 obtain a where x:"x=abs_qt a" using Quotient_abs_rep[OF Quotient_qt,of x] by metis
 have s:"(rawPath (\<lambda>j. Suc (f j)) w (Var 0))[a/0]=rawPath f w a"
  by (induction w) (simp_all add:subst_Var)
 show ?thesis unfolding x lambdaPath_def qbeta s abs_path by simp
qed
lemma lambda_type:
 assumes c:"!!j. G (f j)=funcQ"
 shows "G \<turnstile> lambdaPath f w : funcQ"
 unfolding lambdaPath_def
 apply (rule typing.Abs)
 apply (induction w)
  apply (simp only:rawPath.simps,rule typing.Var,simp)
 apply (simp only:rawPath.simps)
 apply (rule typing.App[where T=dataQ])
  apply (rule typing.Var)
  apply (simp add:c)
 apply assumption
 done
lemma lambda_pos: "pos (abs_qt (lambdaPath conQ w))=abs_qt (lambdaPath conQ w)"
proof -
 have "parS 1 posSub (rawPath (\<lambda>j. Suc (conQ j)) w (Var 0)) =
    rawPath (\<lambda>j. Suc (conQ j)) w (Var 0)"
  by (induction w) (simp_all add:posSub_def)
 then show ?thesis by (simp add:pos.abs_eq lambdaPath_def)
qed

context signatureHH begin
lemma all_read: "LJ {} (allF i b) ==> EX n. LJ {} (b \<bullet> eig i n)"
 by (cases rule:seq.cases) (auto, blast intro:order_refl)
lemma ex_read: "LJ {} (exF i b) ==> EX t. LJ {} (b \<bullet> t)"
 by (cases rule:seq.cases) auto
lemma lj_readQ: "LJ {} (formulaQ m g) ==> EX w. holdsQ {} g w"
proof (cases m)
 case FirstQ
 assume a:"LJ {} (formulaQ m g)"
 obtain n where n:"LJ {} (binderQ FirstQ g \<bullet> eig 0 n)" using all_read[OF a[unfolded FirstQ formulaQ.simps]] by blast
 obtain b where b:"binderQ FirstQ g \<bullet> eig 0 n=exF 0 b" "!!y. b \<bullet> y=bodyQ g (eig 0 n) y"
  using beta_first[of g "eig 0 n"] by blast
 obtain y where y:"LJ {} (b \<bullet> y)" using ex_read[OF n[unfolded b(1)]] by blast
 show ?thesis using readQ[where i="tagQ 0 n" and y=y and g=g] y[unfolded b(2)] by blast
next
 case HigherQ
 assume a:"LJ {} (formulaQ m g)"
 obtain t where t:"LJ {} (binderQ HigherQ g \<bullet> t)" using ex_read[OF a[unfolded HigherQ formulaQ.simps]] by blast
 obtain b where b:"binderQ HigherQ g \<bullet> t=allF 0 b" "!!y. b \<bullet> y=bodyQ g y (t \<bullet> y)"
  using beta_higher[of g t] by blast
 obtain n where n:"LJ {} (b \<bullet> eig 0 n)" using all_read[OF t[unfolded b(1)]] by blast
 show ?thesis using readQ[where i="tagQ 0 n" and y="t \<bullet> eig 0 n" and g=g] n[unfolded b(2)] by blast
qed
end

locale wordHH = signatureHH C sortOf for C sortOf +
 assumes data_sort:"sortOf 0=dataQ" and function_sort:"sortOf 1=funcQ"
 and constructors:"!!i. C (conQ i)=funcQ"
 and predicates:"!!p. C (relQ p)=Arr dataQ propT"
begin
lemma write_prefix:
 assumes h:"holdsQ {} g w"
 shows "U {} (formulaQ m g)"
proof -
 let ?t="abs_qt (lambdaPath conQ w)"
 have t:"hasTy C funcQ ?t" unfolding hasTy_def using lambda_type[where G=C and f=conQ and w=w,OF constructors] by blast
 have r:"U {} (bodyQ g x (?t \<bullet> x))" for x using writeQ[OF h,of x] by (simp only:lambda_app image_empty)
 show ?thesis
 proof (cases m)
  case FirstQ
  show ?thesis unfolding FirstQ formulaQ.simps
  proof (rule seq.ar[where k=0])
   fix n
   obtain b where b:"binderQ FirstQ g \<bullet> eig 0 n=exF 0 b" "!!y. b \<bullet> y=bodyQ g (eig 0 n) y"
    using beta_first[of g "eig 0 n"] by blast
   have ty:"hasTy C dataQ (?t \<bullet> eig 0 n)" by (rule typed_application[OF t names[of 0 n,unfolded data_sort]])
   show "U {} (binderQ FirstQ g \<bullet> eig 0 n)" unfolding b(1)
    apply (rule seq.er[where t="?t \<bullet> eig 0 n"])
     apply (unfold useTerm_def data_sort,rule conjI,rule ty,simp only:pos_app lambda_pos, simp)
    apply (unfold b(2),rule r)
    done
  qed
 next
  case HigherQ
  obtain b where b:"binderQ HigherQ g \<bullet> ?t=allF 0 b" "!!y. b \<bullet> y=bodyQ g y (?t \<bullet> y)"
   using beta_higher[of g ?t] by blast
  show ?thesis unfolding HigherQ formulaQ.simps
   by (rule seq.er[where t="?t"],unfold useTerm_def function_sort,rule conjI,rule t,simp only:lambda_pos,simp,
       unfold b(1),rule seq.ar[where k=0],unfold b(2),rule r)
 qed
qed
lemma lj_paths: "LJ {} (formulaQ m g) = (EX w. holdsQ {} g w)"
 by (blast intro:lj_readQ forget write_prefix)
lemma u_paths: "U {} (formulaQ m g) = (EX w. holdsQ {} g w)"
 by (blast intro:lj_readQ forget write_prefix)
end
end
