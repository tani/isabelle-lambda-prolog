theory Uniformization imports "LP_Kernel.Static" begin

text \<open>Single-conclusion cut-free intuitionistic sequents, following
Miller, Nadathur, Pfenning and Scedrov (1991), sections 2 and 6.
Terms of every simple type, including formulas, live in the same
conversion quotient. Quantifier instantiation is genuine application.\<close>

section \<open>Formulas modulo conversion\<close>

quotient_type qt = dB / "(\<simeq>)"
 by (auto simp:equivp_def reflp_def symp_def transp_def intro:cv_sym cv_trans)
lift_definition symb :: "nat => qt" is Lambda.Var .
lift_definition qa :: "qt => qt => qt" (infixl "\<bullet>" 70) is Lambda.App
 by (rule cv_APP)
definition posSub :: sub where
 "posSub i=(if i=0 then Var 2 else if i=1 then D (D (Var (Suc (Suc 2)))) else Var i)"
lift_definition pos :: "qt => qt" is "parS 0 posSub" by (rule par_cv)

lemma pos_app[simp]: "pos (a \<bullet> b)=pos a \<bullet> pos b" by transfer simp
lemma pos_sym[simp]: "2<=i ==> pos (symb i)=symb i"
 by transfer (simp add:posSub_def)
lemma pos_zero[simp]: "pos (symb 0)=symb 2" by transfer (simp add:posSub_def numeral_eq_Suc)
lemma pos_arrow[simp]: "pos (symb (Suc 0)) \<bullet> a \<bullet> b=symb 2"
 apply transfer
 apply (simp add:posSub_def numeral_eq_Suc)
 apply (rule cv_trans, rule cv_APP, rule cv_step, rule beta_in, rule beta.beta, rule rtranclp.rtrancl_refl)
 apply (simp add:subst_Var numeral_eq_Suc)
 apply (rule cv_trans,rule cv_step,rule beta_in,rule beta.beta)
 by (simp add:subst_Var numeral_eq_Suc)
lemma pos_twice[simp]: "pos (pos x)=pos x"
 apply transfer
 subgoal for x
 proof -
  have "parS n posSub (parS n posSub x)=parS n posSub x" for n
   by (induction x arbitrary:n) (auto simp:posSub_def numeral_eq_Suc split:if_splits)
  then show ?thesis by simp
 qed
 done

definition hasTy where "hasTy C A t = (EX x. C \<turnstile> x : A & t=abs_qt x)"
lemma pos_type:
 assumes c:"C 0=propT" "C 1=Arr propT (Arr propT propT)" "C 2=propT"
 and t:"hasTy C A x"
 shows "hasTy C A (pos x)"
proof -
 have aux:"!!G a T n. G \<turnstile> a : T ==> (!!i. G (n+i)=C i) ==> G \<turnstile> parS n posSub a : T"
 proof -
  fix G a T n assume h:"G \<turnstile> a : T" and e:"!!i. G (n+i)=C i"
  show "G \<turnstile> parS n posSub a : T" using h e
  proof (induction arbitrary:n rule:typing.induct)
   case (Var G i T)
   show ?case
   proof (cases "i<n")
    case False
    then obtain j where j:"i=n+j" by (metis le_add_diff_inverse not_less)
    have a:"C \<turnstile> posSub j : C j" using c by (auto simp:posSub_def numeral_eq_Suc)
    show ?thesis using Var.hyps j rn_type[OF a,where f="(+) n" and H=G, OF Var.prems] by (simp add:Var.prems)
   qed (auto simp:Var.hyps)
  next
   case (Abs G B a T)
   show ?case by (simp only:parS.simps,rule typing.Abs,rule Abs.IH) (simp add:Abs.prems)
  qed (auto intro:typing.App)
 qed
 obtain a where a:"C \<turnstile> a : A" "x=abs_qt a" using t unfolding hasTy_def by blast
 show ?thesis unfolding hasTy_def a(2) pos.abs_eq by (blast intro:aux[OF a(1),where n=0,simplified])
qed

abbreviation conjF where "conjF a b == symb 3 \<bullet> a \<bullet> b"
abbreviation disjF where "disjF a b == symb 4 \<bullet> a \<bullet> b"
abbreviation impF where "impF a b == symb (Suc 0) \<bullet> a \<bullet> b"
abbreviation allF where "allF i b == symb (5+3*i) \<bullet> b"
abbreviation exF where "exF i b == symb (6+3*i) \<bullet> b"
abbreviation eig where "eig i n == symb (7+3*(2^i*(2*n+1)))"

lemma var_eq[simp]: "(symb i=symb j) = (i=j)" by transfer (auto dest:var_cv)
lemma one_eq[simp]: "(symb i \<bullet> a=symb j \<bullet> b) = (i=j & a=b)"
 by transfer (metis app_cv Long.rigid.simps cv_APP var_cv rtranclp.rtrancl_refl)
lemma var_one[simp]: "symb i ~= symb j \<bullet> a"
 by transfer (meson impossible Long.rigid.simps)
lemma var_two[simp]: "symb i ~= symb j \<bullet> a \<bullet> b"
 by transfer (meson impossible Long.rigid.simps)
lemma one_two[simp]: "symb i \<bullet> x ~= symb j \<bullet> a \<bullet> b"
 by transfer (meson impossible app_cv Long.rigid.simps)
lemma two_eq[simp]: "(symb i \<bullet> a \<bullet> b=symb j \<bullet> x \<bullet> y) = (i=j & a=x & b=y)"
 by transfer (metis app_cv Long.rigid.simps cv_APP var_cv rtranclp.rtrancl_refl)
lemmas reverse_eq[simp] = var_one[symmetric] var_two[symmetric] one_two[symmetric]
lemma tags[simp]: "5+3*i ~= (6+3*j::nat)" "6+3*i ~= (5+3*j::nat)" by presburger+
definition atomicF where
 "atomicF g = (g~=symb 0 & g~=symb 2 &
 (ALL a b. g~=conjF a b & g~=disjF a b & g~=impF a b) &
 (ALL i b. g~=allF i b & g~=exF i b))"
lemma not_atom[simp]:
 "~atomicF (symb 0)" "~atomicF (symb 2)" "~atomicF (conjF a b)"
 "~atomicF (disjF a b)" "~atomicF (impF a b)" "~atomicF (allF i b)" "~atomicF (exF i b)"
 unfolding atomicF_def by blast+

section \<open>Signatures and sequent rules\<close>

locale signatureHH =
 fixes C :: env and sortOf :: "nat => ty"
 assumes botT:"C 0=propT" and arrT:"C 1=Arr propT (Arr propT propT)" and topT:"C 2=propT"
 and names:"!!i n. hasTy C (sortOf i) (eig i n)"
begin
lemma typed_application:
 "hasTy C (Arr A B) f ==> hasTy C A x ==> hasTy C B (f \<bullet> x)"
 unfolding hasTy_def by (auto simp:qa.abs_eq intro:typing.App)
lemma typed_sym: "C i=T ==> hasTy C T (symb i)"
 unfolding hasTy_def symb.abs_eq by (blast intro:typing.Var)

abbreviation termAt where "termAt i x == hasTy C (sortOf i) x"
lemma positive_type: "termAt i x ==> termAt i (pos x)" by (rule pos_type[OF botT arrT topT])
definition useTerm where "useTerm u i x = (termAt i x & (u --> pos x=x))"
text \<open>The mode False is LJ with atomic initial sequents and arbitrary
typed witnesses. True forces right introduction at every non-atomic
goal and uses positive witnesses. Eigenparameters use cofinite freshness.\<close>
inductive seq :: "bool => qt set => qt => bool" for u where
 ax: "atomicF a ==> a : P ==> seq u P a"
| tt: "seq u P (symb 2)"
| ff: "~u ==> symb 0 : P ==> seq u P g"
| cr: "seq u P a ==> seq u P b ==> seq u P (conjF a b)"
| dl: "seq u P a ==> seq u P (disjF a b)"
| dr: "seq u P b ==> seq u P (disjF a b)"
| ir: "seq u (insert a P) b ==> seq u P (impF a b)"
| ar: "(!!n. k<=n ==> seq u P (b \<bullet> eig i n)) ==> seq u P (allF i b)"
| er: "useTerm u i t ==> seq u P (b \<bullet> t) ==> seq u P (exF i b)"
| cl: "u --> atomicF g ==> conjF a b : P ==> seq u (insert a (insert b P)) g ==> seq u P g"
| il: "u --> atomicF g ==> impF a b : P ==> seq u P a ==> seq u (insert b P) g ==> seq u P g"
| al: "u --> atomicF g ==> allF i b : P ==> useTerm u i t ==> seq u (insert (b \<bullet> t) P) g ==> seq u P g"
| orL: "~u ==> disjF a b : P ==> seq u (insert a P) g ==> seq u (insert b P) g ==> seq u P g"
| exL: "~u ==> exF i b : P ==> (!!n. k<=n ==> seq u (insert (b \<bullet> eig i n) P) g) ==> seq u P g"

abbreviation U where "U == seq True"
abbreviation LJ where "LJ == seq False"
lemma forget: "U P g ==> LJ P g"
proof (induction rule:seq.induct)
 case ax then show ?case by (auto simp:useTerm_def intro:seq.ax)
next
 case tt then show ?case by (auto simp:useTerm_def intro:seq.tt)
next
 case ff then show ?case by simp
next
 case cr then show ?case by (auto simp:useTerm_def intro:seq.cr)
next
 case dl then show ?case by (auto simp:useTerm_def intro:seq.dl)
next
 case dr then show ?case by (auto simp:useTerm_def intro:seq.dr)
next
 case ir then show ?case by (auto simp:useTerm_def intro:seq.ir)
next
 case (ar k P b i) show ?case by (rule seq.ar[where k=k], use ar in blast)
next
 case er then show ?case by (auto simp:useTerm_def intro:seq.er)
next
 case cl then show ?case by (auto simp:useTerm_def intro:seq.cl)
next
 case il then show ?case by (auto simp:useTerm_def intro:seq.il)
next
 case al then show ?case by (auto simp:useTerm_def intro:seq.al)
next
 case orL then show ?case by simp
next
 case exL then show ?case by simp
qed
lemma weakenU: "U P g ==> P <= Q ==> U Q g"
proof (induction arbitrary:Q rule:seq.induct)
 case ax then show ?case by (blast intro:seq.ax)
next
 case tt then show ?case by (blast intro:seq.tt)
next
 case ff then show ?case by simp
next
 case cr then show ?case by (blast intro:seq.cr)
next
 case dl then show ?case by (blast intro:seq.dl)
next
 case dr then show ?case by (blast intro:seq.dr)
next
 case ir show ?case by (rule seq.ir, rule ir.IH, use ir.prems in auto)
next
 case (ar k P b i) show ?case by (rule seq.ar[where k=k], use ar in blast)
next
 case er then show ?case by (blast intro:seq.er)
next
 case cl show ?case by (rule seq.cl[OF cl.hyps(1) _ cl.IH], use cl in auto)
next
 case il show ?case by (rule seq.il[OF il.hyps(1) _ il.IH(1)[OF il.prems] il.IH(2)], use il in auto)
next
 case al show ?case by (rule seq.al[OF al.hyps(1) _ al.hyps(3) al.IH], use al in auto)
next
 case orL then show ?case by simp
next
 case exL then show ?case by simp
qed
section \<open>Admissible left rules\<close>

definition replaces where
 "replaces P Q = (ALL R a. atomicF a --> U (P Un R) a --> U (Q Un R) a)"
lemma extend_rep:
 "replaces P Q ==> replaces (insert a P) (insert a Q)"
 unfolding replaces_def by (metis Un_insert_left Un_insert_right)
lemma atomic_rep:
 "replaces P Q ==> atomicF a ==> U P a ==> U Q a"
 unfolding replaces_def by (metis Un_empty_right)
lemma permute:
 "U P g ==> replaces P Q ==> U Q g"
proof (induction arbitrary:Q rule:seq.induct)
 case (ir a P b)
 show ?case by (rule seq.ir, rule ir.IH, rule extend_rep[OF ir.prems])
next
 case cl then show ?case by (meson atomic_rep seq.cl)
next
 case il then show ?case by (meson atomic_rep seq.il)
next
 case al then show ?case by (meson atomic_rep seq.al)
next
 case ax then show ?case by (meson atomic_rep seq.ax)
next
 case (ar k P b i) show ?case by (rule seq.ar[where k=k], use ar in blast)
qed (auto intro:seq.tt seq.cr seq.dl seq.dr seq.ar seq.er)
lemma ucl: "conjF a b : P ==> U (insert a (insert b P)) g ==> U P g"
 by (erule_tac P="insert a (insert b P)" in permute, unfold replaces_def, simp only:Un_insert_left, blast intro:seq.cl)
lemma uil: "impF a b : P ==> U P a ==> U (insert b P) g ==> U P g"
 by (erule_tac P="insert b P" in permute, unfold replaces_def, simp only:Un_insert_left, blast intro:seq.il weakenU)
lemma ual: "allF i b : P ==> useTerm True i t ==> U (insert (b \<bullet> t) P) g ==> U P g"
 by (erule_tac P="insert (b \<bullet> t) P" in permute, unfold replaces_def, simp only:Un_insert_left, blast intro:seq.al)
section \<open>Uniformization by simultaneous transformation\<close>

text \<open>Relational presentation of G4 and D4 under paired substitutions.
An arbitrary instance of a flexible goal is paired with its positive
image. Clause heads remain atomic. Quantifier bodies are tested under
all typed arguments, including arguments containing implication or bottom.
At the root the two projections must coincide.\<close>
inductive GP :: "qt => qt => bool" and DP :: "qt => qt => bool" where
 flex: "GP x (pos x)"
| gc: "GP a a' ==> GP b b' ==> GP (conjF a b) (conjF a' b')"
| gd: "GP a a' ==> GP b b' ==> GP (disjF a b) (disjF a' b')"
| gi: "DP a a' ==> GP b b' ==> GP (impF a b) (impF a' b')"
| ga: "(!!t. termAt i t ==> GP (b \<bullet> t) (c \<bullet> pos t)) ==> GP (allF i b) (allF i c)"
| ge: "(!!t. termAt i t ==> GP (b \<bullet> t) (c \<bullet> pos t)) ==> GP (exF i b) (exF i c)"
| fact: "atomicF x ==> atomicF (pos x) ==> DP x (pos x)"
| clause: "GP a a' ==> atomicF x ==> atomicF (pos x) ==> DP (impF a x) (impF a' (pos x))"
| dc: "DP a a' ==> DP b b' ==> DP (conjF a b) (conjF a' b')"
| da: "(!!t. termAt i t ==> DP (b \<bullet> t) (c \<bullet> pos t)) ==> DP (allF i b) (allF i c)"

definition paired where "paired P Q = (ALL a:P. EX b:Q. DP a b)"
lemma more: "paired P Q ==> DP a b ==> paired (insert a P) (insert b Q)"
 unfolding paired_def by blast
lemma axG: "GP x y ==> atomicF x ==> y=pos x" by (cases rule:GP.cases) auto
lemma axD: "DP x y ==> atomicF x ==> y=pos x & atomicF y" by (cases rule:DP.cases) auto
lemma topG: "GP (symb 2) y ==> y=symb 2" by (cases rule:GP.cases) auto
lemma botD: "DP (symb 0) y ==> False" by (cases rule:DP.cases) auto
lemma disD: "DP (disjF a b) y ==> False" by (cases rule:DP.cases) auto
lemma exD: "DP (exF i b) y ==> False" by (cases rule:DP.cases) auto
lemma andD: "DP (conjF a b) y ==> EX c d. y=conjF c d & DP a c & DP b d"
 by (cases rule:DP.cases) auto
lemma impD: "DP (impF a b) y ==> EX c d. y=impF c d & GP a c & DP b d"
 by (cases rule:DP.cases) (auto intro:fact)
lemma allD: "DP (allF i b) y ==> EX c. y=allF i c & (ALL t. termAt i t --> DP (b \<bullet> t) (c \<bullet> pos t))"
 by (cases rule:DP.cases) auto
lemma andG: "GP (conjF a b) y ==> EX c d. y=conjF c d & GP a c & GP b d"
 by (cases rule:GP.cases) (auto intro:flex)
lemma disG: "GP (disjF a b) y ==> EX c d. y=disjF c d & GP a c & GP b d"
 by (cases rule:GP.cases) (auto intro:flex)
lemma impG: "GP (impF a b) y ==> y=symb 2 | (EX c d. y=impF c d & DP a c & GP b d)"
 by (cases rule:GP.cases) auto
lemma flex_app: "GP (b \<bullet> t) (pos b \<bullet> pos t)" using flex[of "b \<bullet> t"] by (simp only:pos_app)
lemma allG: "GP (allF i b) y ==> EX c. y=allF i c & (ALL t. termAt i t --> GP (b \<bullet> t) (c \<bullet> pos t))"
 by (cases rule:GP.cases) (auto intro:flex_app)
lemma exG: "GP (exF i b) y ==> EX c. y=exF i c & (ALL t. termAt i t --> GP (b \<bullet> t) (c \<bullet> pos t))"
 by (cases rule:GP.cases) (auto intro:flex_app)
lemma positive_use: "useTerm False i t ==> useTerm True i (pos t)"
 by (simp add:useTerm_def positive_type)
lemma pickD: "paired P Q ==> a:P ==> EX b:Q. DP a b"
 unfolding paired_def by blast
lemma transform:
 "LJ P g ==> paired P Q ==> GP g y ==> U Q y"
proof (induction arbitrary:Q y rule:seq.induct)
 case ax then show ?case unfolding paired_def by (metis axD axG seq.ax)
next
 case tt then show ?case by (metis topG seq.tt)
next
 case ff then show ?case unfolding paired_def by (blast dest:botD)
next
 case cr then show ?case by (blast dest:andG intro:seq.cr)
next
 case dl then show ?case by (blast dest:disG intro:seq.dl)
next
 case dr then show ?case by (blast dest:disG intro:seq.dr)
next
 case ir then show ?case by (blast dest:impG intro:seq.tt seq.ir more)
next
 case (ar k P b i)
 obtain c where c:"y=allF i c" "ALL t. termAt i t --> GP (b \<bullet> t) (c \<bullet> pos t)"
  using allG[OF ar.prems(2)] by blast
 show ?case unfolding c(1)
 proof (rule seq.ar[where k=k])
  fix n assume h:"k<=n"
  have p:"GP (b \<bullet> eig i n) (c \<bullet> pos (eig i n))" using c(2) names by blast
  show "U Q (c \<bullet> eig i n)" using ar.IH[OF h ar.prems(1) p] by simp
 qed
next
 case (er i t P b)
 obtain c where c:"y=exF i c" "ALL t. termAt i t --> GP (b \<bullet> t) (c \<bullet> pos t)"
  using exG[OF er.prems(2)] by blast
 have g:"GP (b \<bullet> t) (c \<bullet> pos t)" using er.hyps(1) c(2) unfolding useTerm_def by blast
 show ?case unfolding c(1) by (rule seq.er[OF positive_use[OF er.hyps(1)] er.IH[OF er.prems(1) g]])
next
 case (cl g a b P)
 obtain c d where "conjF c d:Q" "DP a c" "DP b d"
  using pickD[OF cl.prems(1) cl.hyps(2)] andD by blast
 then show ?case using cl.IH cl.prems by (blast intro:ucl more)
next
 case (il g a b P)
 obtain c d where "impF c d:Q" "GP a c" "DP b d"
  using pickD[OF il.prems(1) il.hyps(2)] impD by blast
 then show ?case using il.IH il.prems by (blast intro:uil more)
next
 case (al g i b P t)
 obtain c where c:"allF i c:Q" "ALL t. termAt i t --> DP (b \<bullet> t) (c \<bullet> pos t)"
  using pickD[OF al.prems(1) al.hyps(2)] allD by blast
 have d:"DP (b \<bullet> t) (c \<bullet> pos t)" using c(2) al.hyps(3) unfolding useTerm_def by blast
 show ?case by (rule ual[OF c(1) positive_use[OF al.hyps(3)] al.IH[OF more[OF al.prems(1) d] al.prems(2)]])
next
 case orL then show ?case unfolding paired_def by (blast dest:disD)
next
 case exL then show ?case unfolding paired_def by (blast dest:exD)
qed

definition hohh4 where
 "hohh4 P g = (finite P & (ALL a:P. hasTy C propT a & DP a a) & hasTy C propT g & GP g g)"
theorem uniformization:
 "hohh4 P g ==> LJ P g = U P g"
 unfolding hohh4_def by (intro iffI, rule transform[where P=P and g=g], assumption, unfold paired_def, blast, blast, erule forget)

section \<open>Syntactic characterization by templates\<close>

text \<open>Independent G4/D4 grammar. Templates take a stack of quantified
arguments. Binding is specified by the beta equation; a positive atomic
template commutes with pointwise positivization. A rigid head remains
atomic after every instance. No reference to either proof calculus.\<close>
type_synonym template4 = "qt list => qt"
definition positive4 :: "template4 => bool" where
 "positive4 a = (ALL xs. a (map pos xs) = pos (a xs))"
definition rigid4 where "rigid4 a = (positive4 a & (ALL xs. atomicF (a xs)))"
definition binds4 :: "template4 => template4 => bool" where
 "binds4 b f = (ALL xs t. b xs \<bullet> t = f (t#xs))"
inductive G4 :: "template4 => bool" and D4 :: "template4 => bool" where
 atom4: "positive4 a ==> G4 a"
| both4: "G4 a ==> G4 b ==> G4 (\<lambda>xs. conjF (a xs) (b xs))"
| either4: "G4 a ==> G4 b ==> G4 (\<lambda>xs. disjF (a xs) (b xs))"
| local4: "D4 a ==> G4 b ==> G4 (\<lambda>xs. impF (a xs) (b xs))"
| all4: "binds4 b f ==> G4 f ==> G4 (\<lambda>xs. allF i (b xs))"
| exists4: "binds4 b f ==> G4 f ==> G4 (\<lambda>xs. exF i (b xs))"
| rigid_head: "rigid4 a ==> D4 a"
| rule4: "G4 a ==> rigid4 b ==> D4 (\<lambda>xs. impF (a xs) (b xs))"
| and4: "D4 a ==> D4 b ==> D4 (\<lambda>xs. conjF (a xs) (b xs))"
| forall4: "binds4 b f ==> D4 f ==> D4 (\<lambda>xs. allF i (b xs))"

lemma rigid_instances:
 "rigid4 a ==> atomicF (a xs) & atomicF (pos (a xs)) & a (map pos xs)=pos (a xs)"
 unfolding rigid4_def positive4_def by metis
lemma grammar:
 "G4 a ==> GP (a xs) (a (map pos xs))"
 "D4 b ==> DP (b xs) (b (map pos xs))"
proof (induction arbitrary:xs and xs rule:G4_D4.inducts)
 case (atom4 a)
 then show ?case by (simp add:positive4_def flex)
next
 case (all4 b f i)
 show ?case
 proof (rule ga)
  fix t
  show "GP (b xs \<bullet> t) (b (map pos xs) \<bullet> pos t)"
   using all4.IH[of "t#xs"] by (simp only:all4.hyps(1)[unfolded binds4_def,rule_format] list.map)
 qed
next
 case (exists4 b f i)
 show ?case
 proof (rule ge)
  fix t
  show "GP (b xs \<bullet> t) (b (map pos xs) \<bullet> pos t)"
   using exists4.IH[of "t#xs"] by (simp only:exists4.hyps(1)[unfolded binds4_def,rule_format] list.map)
 qed
next
 case (forall4 b f i)
 show ?case
 proof (rule da)
  fix t
  show "DP (b xs \<bullet> t) (b (map pos xs) \<bullet> pos t)"
   using forall4.IH[of "t#xs"] by (simp only:forall4.hyps(1)[unfolded binds4_def,rule_format] list.map)
 qed
next
 case rigid_head then show ?case by (metis rigid_instances fact)
next
 case rule4 then show ?case by (metis rigid_instances clause)
qed (auto intro:gc gd gi dc)

theorem hohh_uniformization:
 assumes fin:"finite P" and clauses:"!!a. a:P ==> EX d. D4 d & d []=a"
 and goal:"G4 g"
 shows "LJ P (g []) = U P (g [])"
proof -
 have p:"paired P P"
 proof (unfold paired_def, intro ballI)
  fix a assume h:"a:P"
  obtain d where d:"D4 d" "d []=a" using clauses[OF h] by blast
  have "DP a a" using grammar(2)[OF d(1),of "[]"] by (simp add:d)
  then show "EX b:P. DP a b" using h by blast
 qed
 have q:"GP (g []) (g [])" using grammar(1)[OF goal,of "[]"] by simp
 show ?thesis by (intro iffI, erule transform[OF _ p q], erule forget)
qed
text \<open>A propositional variable can itself become a compound goal.
The source witness for existential P. P is bottom implies bottom.\<close>
lift_definition ident4 :: qt is "D (Var 0)" .
lemma ident_app[simp]: "ident4 \<bullet> t = t"
 by transfer (rule cv_trans,rule cv_step,rule beta_in,rule beta.beta,simp)
lemma prop_example:
 assumes i:"sortOf i=propT"
 shows "U {} (exF i ident4)"
proof -
 let ?f="\<lambda>xs. case xs of [] => symb 2 | t#ts => t"
 have g:"G4 (\<lambda>xs. exF i ident4)"
  apply (rule exists4[where f="?f" and b="\<lambda>_. ident4"])
   apply (simp add:binds4_def)
  by (rule atom4,auto simp:positive4_def split:list.splits)
 have eq:"LJ {} (exF i ident4) = U {} (exF i ident4)"
  by (rule hohh_uniformization[OF finite.emptyI _ g],simp)
 have h:"useTerm False i (impF (symb 0) (symb 0))"
 proof -
  have t:"C \<turnstile> Var (Suc 0) \<degree> Var 0 \<degree> Var 0 : propT"
   using arrT botT by (auto intro!:typing.App[where T=propT])
  show ?thesis unfolding useTerm_def hasTy_def i symb.abs_eq qa.abs_eq
   by (auto intro!:exI[where x="Var (Suc 0) \<degree> Var 0 \<degree> Var 0"] intro:t simp:botT arrT[unfolded One_nat_def])
 qed
 show ?thesis unfolding eq[symmetric]
  by (rule seq.er[OF h],simp only:ident_app,rule seq.ir,rule seq.ff,auto)
qed
end

ML \<open>
val _ = if null (Thm_Deps.all_oracles @{thms signatureHH.hohh_uniformization
  signatureHH.prop_example signatureHH.uniformization signatureHH.transform signatureHH.permute pos_type})
  then writeln "HOHH uniformization: no oracle dependencies" else error "Unexpected oracle dependency"
\<close>
end
