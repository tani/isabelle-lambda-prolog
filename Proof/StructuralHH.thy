theory StructuralHH imports FocusHH MillerHH begin

type_synonym completions = "(types * sub) set"
type_synonym alignment = "qt set => qt => closure list => types => frameEnv => goal => types => completions => bool"

context signatureHH
begin

text \<open>A local simulation condition. A world B contains possible final
valuations, including their final witness types. Richness is a parameter
so that a refinement can commit to past choices without fixing future
ones. The conditions on calls compare clause instances, never proofs.\<close>
definition premiseF where
 "premiseF bs b = ((bs=[] & b=symb 2) | bs=[b])"
abbreviation laterS where "laterS Z V == (EX Y. V=Z@Y)"
abbreviation matchesS where
 "matchesS s Z L e a X z h == matchesHH s L (atL L e a) (atL L (alloc Z L X z) h)"

inductive layer :: "(types => completions => bool) => alignment => alignment" for rich A where
 endL: "layer rich A P (symb 2) d L e Done Z B"
| bothL: "A P a d L e g Z B ==>
  (!!W Ds. laterS Z W ==> rich W Ds ==> Ds <= B ==> A P b d L e h W Ds) ==>
  layer rich A P (conjF a b) d L e (Both g h) Z B"
| eitherLayer: "A P a d L e g Z B ==> A P b d L e h Z B ==>
  layer rich A P (disjF a b) d L e (Either g h) Z B"
| impL: "A (insert a P) b (Cl p X h u e#d) L e g Z B ==>
  layer rich A P (impF a b) d L e (Local p X h u g) Z B"
| allL: "(!!n. k<=n ==> A P (b \<bullet> eig i n) d (T#L) (Eigen (length L)#e) g Z B) ==>
  layer rich A P (allF i b) d L e (AllG T g) Z B"
| existsLayer: "(!!t. useTerm True i t ==> EX Ds. Ds<=B &
      A P (b \<bullet> t) d L (alloc Z L [T] e) g (extend Z L [T]) Ds) ==>
    (!!V s. (V,s):B ==> laterS (extend Z L [T]) V ==> EX t Ds. useTerm True i t & (V,s):Ds &
      A P (b \<bullet> t) d L (alloc Z L [T] e) g (extend Z L [T]) Ds) ==>
  layer rich A P (exF i b) d L e (ExG T g) Z B"
| atomL: "atomicF a ==> target g p x ==>
    (!!c bs. c:P ==> opensF c a bs ==> EX q X h u z Ds b.
       target g q x & Cl q X h u z:set d & premiseF bs b & Ds<=B &
       (ALL V s. (V,s):Ds --> matchesS s Z L e x X z h) &
       A P b d L (alloc Z L X z) u (extend Z L X) Ds) ==>
    (!!q X h u z V s. target g q x ==> Cl q X h u z:set d ==> (V,s):B ==>
       laterS (extend Z L X) V ==> matchesS s Z L e x X z h ==>
       EX c bs b Ds. c:P & opensF c a bs & premiseF bs b & (V,s):Ds &
       A P b d L (alloc Z L X z) u (extend Z L X) Ds) ==>
  layer rich A P a d L e g Z B"
end

locale structural = signatureHH C sortOf for C sortOf +
 fixes K :: env and rich :: "types => completions => bool" and A :: alignment
 assumes unfoldS: "A P f d L e g Z B ==> layer rich A P f d L e g Z B"
 and lives: "A P f d L e g Z B ==> rich Z B"
 and inhabit: "rich Z B ==> EX H s. witnesses K Z H s & (Z,s):B"
 and narrow: "rich Z B ==> (V,s):B ==> laterS Z W ==> laterS W V ==> EX Ds. rich W Ds & Ds<=B & (V,s):Ds"
begin

definition succeeds where
 "succeeds d L e g Z B = (EX W Ds. laterS Z W & rich W Ds & Ds<=B &
    (ALL V s. (V,s):Ds --> hh (plain s) d L e g Z [] W []))"
lemma end_ok: "A P (symb 2) d L e g Z B ==> succeeds d L e g Z B"
proof -
 assume a:"A P (symb 2) d L e g Z B"
 have g:"g=Done" using unfoldS[OF a] by (cases rule:layer.cases; auto)
 show ?thesis unfolding succeeds_def g
  by (rule exI[of _ Z],rule exI[of _ B],auto intro:hh.truth lives[OF a])
qed

lemma composeS:
 assumes a:"succeeds d L e g Z B"
 and b:"!!W Ds. laterS Z W ==> rich W Ds ==> Ds<=B ==> succeeds d L e h W Ds"
 shows "succeeds d L e (Both g h) Z B"
proof -
 obtain M J where x:"laterS Z M" "rich M J" "J<=B"
   "ALL V s. (V,s):J --> hh (plain s) d L e g Z [] M []"
   using a unfolding succeeds_def by blast
 obtain W N where y:"laterS M W" "rich W N" "N<=J"
   "ALL V s. (V,s):N --> hh (plain s) d L e h M [] W []"
   using b[OF x(1-3)] unfolding succeeds_def by blast
 show ?thesis unfolding succeeds_def
   apply (rule exI[of _ W],rule exI[of _ N],intro conjI allI impI)
      apply (rule transM[OF x(1) y(1)])
     apply (rule y(2))
    apply (rule subset_trans[OF y(3) x(3)])
   apply (rule hh.both[where W=M and U="[]"])
   using x(4) y(3,4) by auto
qed

lemma rel_step: "laterS (extend Z L X) W ==> laterS Z W"
 by (metis extend_def append_assoc)
lemma chainS:
 assumes a:"target g q x" "Cl q X h u z:set d" "Ds<=B"
   "ALL V s. (V,s):Ds --> matchesS s Z L e x X z h"
   "succeeds d L (alloc Z L X z) u (extend Z L X) Ds"
 shows "succeeds d L e g Z B"
proof -
 obtain W J where w:"laterS (extend Z L X) W" "rich W J" "J<=Ds"
   "ALL V s. (V,s):J --> hh (plain s) d L (alloc Z L X z) u (extend Z L X) [] W []"
   using a(5) unfolding succeeds_def by blast
 show ?thesis unfolding succeeds_def
   apply (rule exI[of _ W],rule exI[of _ J],intro conjI allI impI)
      apply (rule rel_step[OF w(1)])
     apply (rule w(2))
    apply (rule subset_trans[OF w(3) a(3)])
   apply (rule hh.backchain[where U="[]",OF a(1,2)])
    using w(3) a(4) w(4) by (auto simp:plain_def)
qed


abbreviation okS where
 "okS P a == (ALL d L e g Z B. A P a d L e g Z B --> succeeds d L e g Z B)"

lemma liftS:
 assumes a:"succeeds d L e g Z B"
 and b:"!!s W. hh (plain s) d L e g Z [] W [] ==> hh (plain s) d' L' e' g' Z [] W []"
 shows "succeeds d' L' e' g' Z B"
proof -
 obtain W J where r:"laterS Z W" "rich W J" "J<=B"
  "ALL V s. (V,s):J --> hh (plain s) d L e g Z [] W []" using a unfolding succeeds_def by blast
 show ?thesis unfolding succeeds_def by (rule exI[of _ W],rule exI[of _ J],use r in \<open>auto intro:b\<close>)
qed
lemma from_left: "okS P a ==> okS P (disjF a b)"
proof (intro allI impI)
 fix d L e g Z B
 assume ih:"okS P a" and a:"A P (disjF a b) d L e g Z B"
 obtain x y where r:"g=Either x y" "A P a d L e x Z B"
   using unfoldS[OF a] by (cases rule:layer.cases; auto)
 show "succeeds d L e g Z B" unfolding r(1) by (rule liftS[OF ih[rule_format,OF r(2)]],rule hh.first,assumption)
qed
lemma from_right: "okS P b ==> okS P (disjF a b)"
proof (intro allI impI)
 fix d L e g Z B
 assume ih:"okS P b" and a:"A P (disjF a b) d L e g Z B"
 obtain x y where r:"g=Either x y" "A P b d L e y Z B"
   using unfoldS[OF a] by (cases rule:layer.cases; auto)
 show "succeeds d L e g Z B" unfolding r(1) by (rule liftS[OF ih[rule_format,OF r(2)]],rule hh.second,assumption)
qed
lemma from_imp: "okS (insert a P) b ==> okS P (impF a b)"
proof (intro allI impI)
 fix d L e g Z B
 assume ih:"okS (insert a P) b" and a:"A P (impF a b) d L e g Z B"
 obtain p X h u x where r:"g=Local p X h u x" "A (insert a P) b (Cl p X h u e#d) L e x Z B"
   using unfoldS[OF a] by (cases rule:layer.cases; auto)
 show "succeeds d L e g Z B" unfolding r(1) by (rule liftS[OF ih[rule_format,OF r(2)]],rule hh.imply,assumption)
qed
lemma from_all:
 assumes ih:"!!n. k<=n ==> okS P (b \<bullet> eig i n)"
 shows "okS P (allF i b)"
proof (intro allI impI)
 fix d L e g Z B
 assume a:"A P (allF i b) d L e g Z B"
 obtain j T x where h:"g=AllG T x"
   "!!n. j<=n ==> A P (b \<bullet> eig i n) d (T#L) (Eigen (length L)#e) x Z B"
   using unfoldS[OF a] by (cases rule:layer.cases; auto)
 have r:"succeeds d (T#L) (Eigen (length L)#e) x Z B"
   by (rule ih[of "max k j",rule_format],simp,rule h(2),simp)
 show "succeeds d L e g Z B" unfolding h(1) by (rule liftS[OF r],rule hh.generic,assumption)
qed
lemma from_ex:
 assumes w:"useTerm True i t" and ih:"okS P (b \<bullet> t)"
 shows "okS P (exF i b)"
proof (intro allI impI)
 fix d L e g Z B
 assume a:"A P (exF i b) d L e g Z B"
 obtain T x Ds where h:"g=ExG T x" "Ds<=B"
   "A P (b \<bullet> t) d L (alloc Z L [T] e) x (extend Z L [T]) Ds"
   using unfoldS[OF a] by (cases rule:layer.cases; auto; metis w)
 obtain W J where r:"laterS (extend Z L [T]) W" "rich W J" "J<=Ds"
   "ALL V s. (V,s):J --> hh (plain s) d L (alloc Z L [T] e) x (extend Z L [T]) [] W []"
   using ih[rule_format,OF h(3)] unfolding succeeds_def by blast
 show "succeeds d L e g Z B" unfolding h(1) succeeds_def
   by (rule exI[of _ W],rule exI[of _ J], use rel_step[OF r(1)] r(2,4) subset_trans[OF r(3) h(2)] in \<open>blast intro:hh.witness\<close>)
qed


theorem forwardS:
 "reduceF P f ==> A P f d L e g Z B ==> succeeds d L e g Z B"
proof (induction arbitrary:d L e g Z B rule:hhreduction)
 case endS then show ?case by (rule end_ok)
next
 case bothS
 from unfoldS[OF bothS.prems] show ?case
   apply (cases rule:layer.cases; simp_all)
   apply (rule composeS)
    apply (rule bothS.IH(1), force)
   apply (rule bothS.IH(2))
   by metis
next
 case leftS show ?case by (rule from_left[rule_format,OF _ leftS.prems],blast intro:leftS.IH)
next
 case rightS show ?case by (rule from_right[rule_format,OF _ rightS.prems],blast intro:rightS.IH)
next
 case localS show ?case by (rule from_imp[rule_format,OF _ localS.prems],blast intro:localS.IH)
next
 case (eigenS k P b i)
 show ?case by (rule from_all[where k=k,rule_format,OF _ eigenS.prems],blast intro:eigenS.IH)
next
 case witS show ?case by (rule from_ex[rule_format,OF witS.hyps(1) _ witS.prems],blast intro:witS.IH)
next
 case (atomS a c P bs)
 have h:"!!b d L e g Z B. premiseF bs b ==> A P b d L e g Z B ==> succeeds d L e g Z B"
   unfolding premiseF_def by (auto intro:end_ok atomS.IH)
 from unfoldS[OF atomS.prems] show ?case
 proof (cases rule:layer.cases)
  case (atomL p x)
  obtain q X u v z Ds b where j:"target g q x" "Cl q X u v z:set d" "premiseF bs b" "Ds<=B"
    "ALL V s. (V,s):Ds --> matchesS s Z L e x X z u"
    "A P b d L (alloc Z L X z) v (extend Z L X) Ds"
   using atomL(3)[OF atomS.hyps(2,3)] by auto
  show ?thesis by (rule chainS[OF j(1,2,4,5) h[OF j(3,6)]])
 qed (use atomS.hyps(1) in auto)
qed


lemma target_unique: "target g p x ==> target g q y ==> x=y"
 by (cases g; simp_all)
lemma pickS: "atomicF a ==> c:P ==> opensF c a bs ==> premiseF bs b ==> reduceF P b ==> reduceF P a"
 unfolding premiseF_def by (rule callF,assumption,assumption,rule closeF,assumption,auto)

theorem backwardS:
 assumes h:"hh (plain s) d L e g Z I W J"
 and v:"laterS W V" and a:"A P f d L e g Z B" and m:"(V,s):B"
 shows "reduceF P f"
 using h v a m
proof (induction arbitrary:P f B rule:hh.induct)
 case truth
 from unfoldS[OF truth.prems(2)] show ?case by (cases rule:layer.cases; auto intro:doneF)
next
 case equal
 from unfoldS[OF equal.prems(2)] show ?case by (cases rule:layer.cases; simp)
next
 case (both d L e g Z I M U h W J)
 have l:"laterS Z M" by (rule growsM[OF both.hyps(1)])
 have r:"laterS M V" by (rule transM[OF growsM[OF both.hyps(2)] both.prems(1)])
 obtain Ds where x:"rich M Ds" "Ds<=B" "(V,s):Ds" using narrow[OF lives[OF both.prems(2)] both.prems(3) l r] by blast
 from unfoldS[OF both.prems(2)] show ?case
   by (cases rule:layer.cases; simp_all; use both.IH(1)[OF r _ both.prems(3)] both.IH(2)[OF both.prems(1) _ x(3)] l x in \<open>blast intro:bothF\<close>)
next
 case first
 from unfoldS[OF first.prems(2)] show ?case
  by (cases rule:layer.cases; simp_all; blast intro:leftF first.IH[OF first.prems(1) _ first.prems(3)])
next
 case second
 from unfoldS[OF second.prems(2)] show ?case
  by (cases rule:layer.cases; simp_all; blast intro:rightF second.IH[OF second.prems(1) _ second.prems(3)])
next
 case generic
 from unfoldS[OF generic.prems(2)] show ?case
  apply (cases rule:layer.cases; simp_all)
  subgoal for k b i
    apply (rule eigenF[where k=k],rule generic.IH[OF generic.prems(1) _ generic.prems(3)])
    by simp
  done
next
 case witness
 note v=transM[OF growsM[OF witness.hyps] witness.prems(1)]
 from unfoldS[OF witness.prems(2)] show ?case
  by (cases rule:layer.cases; simp_all; use witness.prems(3) v witness.IH[OF witness.prems(1)] in \<open>blast intro:witnessF\<close>)
next
 case imply
 from unfoldS[OF imply.prems(2)] show ?case
   by (cases rule:layer.cases; simp_all; blast intro:localF imply.IH[OF imply.prems(1) _ imply.prems(3)])
next
 case (backchain g p x X h b z d Z L I e U W J)
 note v=transM[OF growsM[OF backchain.hyps(4)] backchain.prems(1)]
 have r:"matchesS s Z L e x X z h" using backchain.hyps(3) by (simp add:plain_def)
 from unfoldS[OF backchain.prems(2)] show ?case
 proof (cases rule:layer.cases)
  case (atomL q y)
  have eq:"x=y" by (rule target_unique[OF backchain.hyps(1)],use atomL in blast)
  obtain c bs a Ds where j:"c:P" "opensF c f bs" "premiseF bs a" "(V,s):Ds"
    "A P a d L (alloc Z L X z) b (extend Z L X) Ds"
    using atomL backchain.hyps(1,2) v r backchain.prems(3) unfolding eq by blast
  show ?thesis by (rule pickS[OF _ j(1-3) backchain.IH[OF backchain.prems(1) j(5,4)]],use atomL in blast)
 qed (use backchain.hyps(1) in auto)
qed


definition linked where
 "linked P f Ds X g = (wellTyped K Ds X g &
  (EX B. A P f (map closeRule Ds) [] (alloc [] [] X []) g X B &
    (ALL V H s. witnesses K V H s --> laterS X V --> (V,s):B)))"

theorem structural_uniform:
 assumes link:"linked P f Ds X g"
 shows "U P f = (EX V H s. uniform K Ds X g V H s)"
proof -
 obtain B where t:"wellTyped K Ds X g" and a:"A P f (map closeRule Ds) [] (alloc [] [] X []) g X B"
   and all:"ALL V H s. witnesses K V H s --> laterS X V --> (V,s):B"
   using link unfolding linked_def by blast
 show ?thesis unfolding focused_U
 proof
  assume h:"reduceF P f"
  obtain W J where r:"rich W J" and p:"ALL V s. (V,s):J -->
    hh (plain s) (map closeRule Ds) [] (alloc [] [] X []) g X [] W []"
    using forwardS[OF h a] unfolding succeeds_def by blast
  obtain H s where w:"witnesses K W H s" "(W,s):J" using inhabit[OF r] by blast
  show "EX V H s. uniform K Ds X g V H s" using t w p unfolding uniform_def by blast
 next
  assume "EX V H s. uniform K Ds X g V H s"
  then obtain V H s where w:"witnesses K V H s"
    and h:"hh (plain s) (map closeRule Ds) [] (alloc [] [] X []) g X [] V []"
    unfolding uniform_def by blast
  have v:"laterS V V" by (metis append_Nil2)
  show "reduceF P f" by (rule backwardS[OF h v a all[rule_format,OF w growsM[OF h]]])
 qed
qed

theorem structural_machine:
 assumes fin:"finite P" and prog:"!!c. c:P ==> EX d. D4 d & d []=c" and goal:"G4 f"
 and link:"linked P (f []) Ds X g" and safe:"safeM K Ds X g"
 shows "LJ P (f []) = (EX n. executeWam n K Ds X g ~= [])"
 by (simp only:hohh_uniformization[OF fin prog goal] structural_uniform[OF link] safe_machine[OF safe])
end

ML \<open>
val _ = if null (Thm_Deps.all_oracles @{thms structural.structural_uniform
  structural.structural_machine completeM safe_machine})
 then writeln "Structural correspondence: no oracle dependencies" else error "Unexpected oracle dependency"
\<close>

section \<open>Completion sets determined by allocated variables\<close>

definition extensionsS where
 "extensionsS K Z = {(V,s). (EX Y. V=Z@Y) & (EX H. witnesses K V H s)}"
definition openS where
 "openS K Z B = (B <= extensionsS K Z &
   (ALL W. (EX Y. W=Z@Y) --> (EX s. (W,s):B)) &
   (ALL V s W t. (V,s):B --> (W,t):extensionsS K Z -->
     (ALL i<length Z. s (meta i)=t (meta i)) --> (W,t):B))"

lemma selfS: "witnesses K W (world K W) Var"
proof -
 have a:"agrees meta K (world K W)" by (auto simp:world_eq agrees_def sig_def)
 have b:"world K W \<turnstile> Var (meta i) : telescope (doms W i) (Atom (results W i))" for i
   by (rule typing.Var, simp add:world_def pick_def doms_def results_def decompose)
 show ?thesis using a b unfolding witnesses_def substitution_def by blast
qed
lemma initialS: "openS K Z (extensionsS K Z)"
 unfolding openS_def extensionsS_def by (auto; blast intro:selfS)
lemma inhabitS: "openS K Z B ==> EX H s. witnesses K Z H s & (Z,s):B"
proof -
 assume a:"openS K Z B"
 have v:"EX Y. Z=Z@Y" by (metis append_Nil2)
 obtain s where h:"(Z,s):B" using conjunct1[OF conjunct2[OF a[unfolded openS_def]],rule_format,OF v] by blast
 have "(Z,s):extensionsS K Z" by (rule subsetD[OF conjunct1[OF a[unfolded openS_def]] h])
 then show ?thesis using h unfolding extensionsS_def by auto
qed
lemma narrowS:
 assumes a:"openS K Z B" and m:"(V,s):B" and p:"EX Y. W=Z@Y" and q:"EX Y. V=W@Y"
 shows "EX Ds. openS K W Ds & Ds<=B & (V,s):Ds"
proof -
 let ?D="B Int extensionsS K W"
 have sub:"extensionsS K W <= extensionsS K Z"
   unfolding extensionsS_def using p by (auto; metis append_assoc)
 have t:"!!U u. (U,u):B ==> (EX Y. U=W@Y) ==> (U,u):extensionsS K W"
   using conjunct1[OF a[unfolded openS_def]] unfolding extensionsS_def by auto
 have h:"ALL U. (EX Y. U=W@Y) --> (EX u. (U,u):?D)"
 proof (intro allI impI)
  fix U assume u:"EX Y. U=W@Y"
  obtain s where b:"(U,s):B" using conjunct1[OF conjunct2[OF a[unfolded openS_def]],rule_format,OF transM[OF p u]] by blast
  show "EX s. (U,s):?D" by (rule exI[of _ s],simp add:b t[OF b u])
 qed
 have n:"length Z <= length W" using p by auto
 have r:"openS K W ?D" unfolding openS_def
 proof (intro conjI Int_lower2 h allI impI)
  fix V s U u assume m:"(V,s):?D" and l:"(U,u):extensionsS K W"
    and eq:"ALL i<length W. s (meta i)=u (meta i)"
  have f:"ALL i<length Z. s (meta i)=u (meta i)" using n eq by auto
  have b:"(V,s):B" using m by simp
  have "(U,u):B" by (rule conjunct2[OF conjunct2[OF a[unfolded openS_def]],rule_format,OF b subsetD[OF sub l] f[rule_format]])
  then show "(U,u):?D" using l by simp
 qed
 show ?thesis by (rule exI[of _ ?D],use r m t[OF m q] in auto)
qed

context signatureHH
begin

definition alignedS where
 "alignedS K P f Ds X g = (wellTyped K Ds X g & (EX A.
    A P f (map closeRule Ds) [] (alloc [] [] X []) g X (extensionsS K X) &
    (ALL Q a d L e u Z B. A Q a d L e u Z B -->
      openS K Z B & layer (openS K) A Q a d L e u Z B)))"

theorem aligned_uniform:
 assumes m:"alignedS K P f Ds X g"
 shows "U P f = (EX V H s. uniform K Ds X g V H s)"
proof -
 obtain A where t:"wellTyped K Ds X g"
   and a:"A P f (map closeRule Ds) [] (alloc [] [] X []) g X (extensionsS K X)"
   and h:"!!Q b d L e u Z B. A Q b d L e u Z B ==> openS K Z B & layer (openS K) A Q b d L e u Z B"
   using m unfolding alignedS_def by blast
 interpret j: structural C sortOf K "openS K" A
   by (unfold_locales,rule conjunct2[OF h],assumption,rule conjunct1[OF h],assumption,rule inhabitS,assumption,rule narrowS,assumption+)
 have l:"j.linked P f Ds X g" unfolding j.linked_def
   by (intro conjI t,rule exI[of _ "extensionsS K X"],use a in \<open>auto simp:extensionsS_def\<close>)
 show ?thesis by (rule j.structural_uniform[OF l])
qed

theorem aligned_machine:
 assumes fin:"finite P" and prog:"!!c. c:P ==> EX d. D4 d & d []=c" and goal:"G4 f"
 and link:"alignedS K P (f []) Ds X g" and safe:"safeM K Ds X g"
 shows "LJ P (f []) = (EX n. executeWam n K Ds X g ~= [])"
 by (simp only:hohh_uniformization[OF fin prog goal] aligned_uniform[OF link] safe_machine[OF safe])
end

ML \<open>
val _ = if null (Thm_Deps.all_oracles @{thms signatureHH.aligned_machine initialS})
 then writeln "Completion sets: no oracle dependencies" else error "Unexpected oracle dependency"
\<close>
end
