theory QuantifiedExamples imports QuantifiedMachine begin

text \<open>One common source signature for both prefixes. The residue
classes distinguish the data, predicate and function eigenparameters.\<close>
abbreviation binaryQ where "binaryQ == Arr propT (Arr propT propT)"
abbreviation quantQ where "quantQ a == Arr (Arr a propT) propT"
definition sortsQ :: "nat=>ty" where
 "sortsQ i=(if i=0 then dataQ else if i=2 then Arr dataQ propT else funcQ)"
definition sourceQ :: env where
 "sourceQ j=(if j=0 | j=2 then propT else if j<5 then binaryQ else
   if j=5 | j=6 then quantQ dataQ else if j=9 then quantQ funcQ else
   if j mod 6 = 4 then dataQ else if j mod 24 = 19 then Arr dataQ propT else funcQ)"
lemma type_tag: "sourceQ (tagQ i n)=sortsQ i"
proof (cases i)
 case 0 then show ?thesis unfolding sourceQ_def sortsQ_def by (simp;presburger)
next
 case (Suc k) show ?thesis
 proof (cases k)
  case 0
  have j:"i=1" using Suc 0 by simp
  have a:"(13+12*n) mod 6 ~= 4" by presburger
  have b:"(13+12*n) mod 24 ~= 19" by presburger
  show ?thesis unfolding j sourceQ_def sortsQ_def by (simp add:a b)
 next
  case (Suc l) show ?thesis
  proof (cases l)
   case 0 then show ?thesis using \<open>i=Suc k\<close> \<open>k=Suc l\<close> unfolding sourceQ_def sortsQ_def by (simp;presburger)
  next
   case (Suc m)
   have eq:"i=Suc (Suc (Suc m))" using Suc \<open>i=Suc k\<close> \<open>k=Suc l\<close> by simp
   have a:"sourceQ (7+3*(8*j))=funcQ" for j unfolding sourceQ_def by (auto;presburger)
   have b:"tagQ i n=7+3*(8*(2^m*(2*n+1)))" by (simp add:eq power_Suc algebra_simps)
   show ?thesis unfolding b a sortsQ_def by (simp add:eq)
  qed
 qed
qed
interpretation concreteQ: wordHH sourceQ sortsQ
proof
 show "sourceQ 0=propT" "sourceQ 1=binaryQ" "sourceQ 2=propT" by (simp_all add:sourceQ_def)
 show "hasTy sourceQ (sortsQ i) (eig i n)" for i n
  unfolding hasTy_def symb.abs_eq by (intro exI[where x="Var (tagQ i n)"] conjI,rule typing.Var,rule type_tag,rule refl)
 show "sortsQ 0=dataQ" "sortsQ 1=funcQ" by (simp_all add:sortsQ_def)
 show "sourceQ (conQ i)=funcQ" for i by (simp only:type_tag,simp add:sortsQ_def)
 show "sourceQ (relQ p)=Arr dataQ propT" for p by (simp only:type_tag,simp add:sortsQ_def)
qed


section \<open>Source typing and membership in HOHH\<close>

lemma raw_body_type:
 assumes e:"!!j. G (2+j)=sourceQ j" and x:"G \<turnstile> x : dataQ" and y:"G \<turnstile> y : dataQ"
 shows "G \<turnstile> rawBody 2 g x y : propT"
proof -
 have b:"G \<turnstile> Var (2+i) \<degree> a \<degree> c : propT"
  if "sourceQ i=binaryQ" "G \<turnstile> a : propT" "G \<turnstile> c : propT" for a c i
  by (rule typing.App[where T=propT],rule typing.App[where T=propT],rule typing.Var,
      rule trans[OF e that(1)],rule that(2),rule that(3))
 have f:"G \<turnstile> rawPath (\<lambda>j. 2+conQ j) u z : dataQ" if t:"G \<turnstile> z : dataQ" for u z
 proof (induction u)
  case Nil show ?case unfolding rawPath.simps by (rule t)
 next
  case (Cons i u)
  have c:"sourceQ (conQ i)=funcQ" by (simp only:type_tag,simp add:sortsQ_def)
  show ?case unfolding rawPath.simps by (rule typing.App[where T=dataQ],rule typing.Var,rule trans[OF e c],rule Cons.IH)
 qed
 have a:"G \<turnstile> rawAtom 2 p v z : propT" if t:"G \<turnstile> z : dataQ" for p v z
 proof -
  have c:"sourceQ (relQ p)=Arr dataQ propT" by (simp only:type_tag,simp add:sortsQ_def)
  show ?thesis by (rule typing.App[where T=dataQ],rule typing.Var,rule trans[OF e c],rule f[OF t])
 qed
 show ?thesis
 proof (induction g)
  case Win show ?case unfolding rawBody.simps by (rule typing.Var,rule trans[OF e],simp add:sourceQ_def)
 next
  case Test show ?case unfolding rawBody.simps by (rule a[OF y])
 next
  case JoinQ show ?case unfolding rawBody.simps by (rule b[OF _ JoinQ.IH],simp add:sourceQ_def)
 next
  case ChoiceQ show ?case unfolding rawBody.simps by (rule b[OF _ ChoiceQ.IH],simp add:sourceQ_def)
 next
  case RuleQ show ?case unfolding rawBody.simps
   by (rule b[OF _ b[OF _ RuleQ.IH(1) a[OF x]] RuleQ.IH(2)],simp_all add:sourceQ_def)
 qed
qed

lemma matrix_type:
 "sourceQ\<langle>0:A\<rangle>\<langle>0:dataQ\<rangle> \<turnstile> matrixD m g : propT"
 if "A=(case m of FirstQ => dataQ | HigherQ => funcQ)"
proof -
 have e:"!!j. (sourceQ\<langle>0:A\<rangle>\<langle>0:dataQ\<rangle>) (2+j)=sourceQ j" by (simp add:numeral_2_eq_2)
 show ?thesis
 proof (cases m)
  case FirstQ
  have a:"A=dataQ" using that FirstQ by simp
  show ?thesis unfolding FirstQ matrixD.simps
   by (rule raw_body_type[OF e],rule typing.Var,simp add:a,rule typing.Var,simp)
 next
  case HigherQ
  have a:"A=funcQ" using that HigherQ by simp
  show ?thesis unfolding HigherQ matrixD.simps
   by (rule raw_body_type[OF e],rule typing.Var,simp,rule typing.App[where T=dataQ],
       rule typing.Var,simp add:a,rule typing.Var,simp)
 qed
qed
lemma formula_type: "hasTy sourceQ propT (formulaQ m g)"
proof (cases m)
 case FirstQ
 show ?thesis unfolding FirstQ formulaQ.simps binderQ_def hasTy_def symb.abs_eq qa.abs_eq
  by (rule exI,rule conjI[rotated],rule refl,rule typing.App[where T="Arr dataQ propT"],rule typing.Var,
      simp add:sourceQ_def,rule typing.Abs,rule typing.App[where T="Arr dataQ propT"],rule typing.Var,
      simp add:sourceQ_def,rule typing.Abs,rule matrix_type,simp)
next
 case HigherQ
 show ?thesis unfolding HigherQ formulaQ.simps binderQ_def hasTy_def symb.abs_eq qa.abs_eq
  by (rule exI,rule conjI[rotated],rule refl,rule typing.App[where T="Arr funcQ propT"],rule typing.Var,
      simp add:sourceQ_def,rule typing.Abs,rule typing.App[where T="Arr dataQ propT"],rule typing.Var,
      simp add:sourceQ_def,rule typing.Abs,rule matrix_type,simp)
qed

lemma pos_atomQ: "pos (atomQ p u x)=atomQ p u (pos x)"
 by (induction u; simp)
context signatureHH begin
lemma matrix_gp: "GP (bodyQ g x y) (bodyQ g (pos x) (pos y))"
proof (induction g)
 case Win show ?case using flex[of "symb 2"] by simp
next
 case (Test p u) show ?case unfolding bodyQ.simps by (rule flex[of "atomQ p u y",unfolded pos_atomQ])
next
 case (RuleQ p v b g)
 have h:"DP (impF (bodyQ b x y) (atomQ p v x)) (impF (bodyQ b (pos x) (pos y)) (atomQ p v (pos x)))"
  by (rule clause[OF RuleQ.IH(1),of "atomQ p v x",unfolded pos_atomQ],rule rel_atom,rule rel_atom)
 show ?case unfolding bodyQ.simps by (rule gi[OF h RuleQ.IH(2)])
qed (auto intro:gc gd)
lemma prefix_gp: "GP (formulaQ m g) (formulaQ m g)"
proof (cases m)
 case FirstQ
 show ?thesis unfolding FirstQ formulaQ.simps
 proof (rule ga)
  fix t
  obtain a where a:"binderQ FirstQ g \<bullet> t=exF 0 a" "!!u. a \<bullet> u=bodyQ g t u"
   using beta_first[of g t] by blast
  obtain b where b:"binderQ FirstQ g \<bullet> pos t=exF 0 b" "!!u. b \<bullet> u=bodyQ g (pos t) u"
   using beta_first[of g "pos t"] by blast
  show "GP (binderQ FirstQ g \<bullet> t) (binderQ FirstQ g \<bullet> pos t)"
   unfolding a(1) b(1) by (rule ge,unfold a(2) b(2),rule matrix_gp)
 qed
next
 case HigherQ
 show ?thesis unfolding HigherQ formulaQ.simps
 proof (rule ge)
  fix t
  obtain a where a:"binderQ HigherQ g \<bullet> t=allF 0 a" "!!u. a \<bullet> u=bodyQ g u (t \<bullet> u)"
   using beta_higher[of g t] by blast
  obtain b where b:"binderQ HigherQ g \<bullet> pos t=allF 0 b" "!!u. b \<bullet> u=bodyQ g u (pos t \<bullet> u)"
   using beta_higher[of g "pos t"] by blast
  show "GP (binderQ HigherQ g \<bullet> t) (binderQ HigherQ g \<bullet> pos t)"
   unfolding a(1) b(1) by (rule ga,unfold a(2) b(2),rule matrix_gp[where y="t \<bullet> u" for u,unfolded pos_app])
 qed
qed
end
theorem quantified_hohh4: "concreteQ.hohh4 {} (formulaQ m g)"
 by (simp add:concreteQ.hohh4_def formula_type concreteQ.prefix_gp)


theorem quantified_uniformization:
 "signatureHH.seq sourceQ sortsQ False {} (formulaQ m g) =
  signatureHH.seq sourceQ sortsQ True {} (formulaQ m g)"
 by (rule concreteQ.uniformization[OF quantified_hohh4])

section \<open>Shared witnesses and genuine backchaining\<close>

text \<open>The first call uses the second predicate via the rule body.
Both occurrences must instantiate the shared unknown identically.\<close>
definition sharedQ where
 "sharedQ u v = AssumeQ 1 v (RuleQ 0 u (Test 1 []) (JoinQ (Test 0 []) (Test 1 [])))"
lemma shared_yes: "holdsQ {} (sharedQ w w) w"
 unfolding sharedQ_def
 apply (rule holdsQ.ruleQ,rule holdsQ.ruleQ,rule holdsQ.joinQ)
  apply (rule holdsQ.testQ[where b="Test 1 []"],simp)
  apply (rule holdsQ.testQ[where b=Win],simp,rule holdsQ.winQ)
 apply (rule holdsQ.testQ[where b=Win],simp,rule holdsQ.winQ)
 done
inductive_cases rule_invQ: "holdsQ A (RuleQ p v b g) w"
inductive_cases pair_invQ: "holdsQ A (JoinQ g h) w"
inductive_cases call_invQ: "holdsQ A (Test p u) w"
lemma shared_only: "holdsQ {} (sharedQ u v) w ==> u=v"
 unfolding sharedQ_def
 by (elim rule_invQ pair_invQ call_invQ; auto)
theorem shared_execution:
 "(EX n V S K s. (V,S,K,s):set (executeWam n sigQ [] [] (queryQ m (sharedQ u v)))) = (u=v)"
 unfolding concreteQ.quantified_machine_iff[symmetric] concreteQ.lj_paths
 by (metis shared_only shared_yes)

ML \<open>
val _ = if null (Thm_Deps.all_oracles @{thms quantified_uniformization quantified_hohh4 shared_execution concreteQ.quantified_uniform
 concreteQ.quantified_machine_iff concreteQ.quantified_complete})
 then writeln "Concrete quantified HH: no oracle dependencies" else error "Unexpected oracle dependency"
\<close>
end
