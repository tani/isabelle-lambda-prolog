theory Typed imports STLC begin

type_synonym tel = "nat \<Rightarrow> ty list"
definition arity :: "tel \<Rightarrow> nat \<Rightarrow> nat" where "arity E x=length (E x)"
definition formal :: "tel \<Rightarrow> nat \<Rightarrow> env" where "formal E x i= E x ! i"
definition residual :: "tel \<Rightarrow> mask \<Rightarrow> tel" where
 "residual E M x = map (formal E x) (coords (arity E) M x)"

inductive ot :: "env \<Rightarrow> tel \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> env \<Rightarrow> obj \<Rightarrow> ty \<Rightarrow> bool"
 for C K R where
 oc: "ot C K R G (Co c) (C c)"
| oi: "ot C K R G (Ix i) (G i)"
| oa: "ot C K R G f (Arr A B) \<Longrightarrow> ot C K R G a A \<Longrightarrow> ot C K R G (Ap f a) B"
| ol: "ot C K R (G\<langle>0:A\<rangle>) b B \<Longrightarrow> ot C K R G (Lam b) (Arr A B)"
| opm: "map G js=K x \<Longrightarrow> ot C K R G (Par x js) (Atom (R x))"
lemma allow_shift:
 "(\<lambda>i. (H\<langle>0:A\<rangle>) (up f i) = (G\<langle>0:A\<rangle>) i) = allow (\<lambda>i. H (f i)=G i)"
 by (rule ext,rename_tac i,case_tac i) auto
lemma ot_ren:
 "ot C K R G t T \<Longrightarrow> within (\<lambda>i. H (f i)=G i) t \<Longrightarrow> ot C K R H (ren f t) T"
proof (induction arbitrary:H f rule:ot.induct)
 case (opm G js x)
 have "map H (map f js) = map G js" using opm.prems by (auto intro:map_cong)
 then show ?case using opm.hyps by (simp add: ot.opm)
next
 case (oa G u A B a) show ?case by (simp only:ren.simps,rule ot.oa[where A=A],rule oa.IH(1),use oa.prems in simp,rule oa.IH(2),use oa.prems in simp)
qed (auto simp:allow_shift intro:ot.intros,metis ot.oi)

fun headP where
 "headP (Con c) = True" | "headP (Ind i) = True"
| "headP (Patterns.App a b) = headP a" | "headP _ = False"
lemma head_move[simp]: "headP (moveP p a)=headP a" by (induction a arbitrary:p) auto
lemma head_rep: "headP a \<Longrightarrow> headP (replaceP s a)" by (induction a) auto

inductive pt :: "env \<Rightarrow> tel \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> valn \<Rightarrow> env \<Rightarrow> pat \<Rightarrow> ty \<Rightarrow> bool"
 for C E R v where
 pc: "pt C E R v G (Con c) (C c)"
| pi: "pt C E R v G (Ind i) (G i)"
| pa: "headP f \<Longrightarrow> pt C E R v G f (Arr A B) \<Longrightarrow> pt C E R v G a A \<Longrightarrow> pt C E R v G (Patterns.App f a) B"
| pl: "pt C E R v (G\<langle>0:A\<rangle>) b B \<Longrightarrow> pt C E R v G (Patterns.Abs b) (Arr A B)"
| ph: "within (\<lambda>i. G (runP p i)=formal E x i) (v x) \<Longrightarrow> pt C E R v G (Hole x p) (Atom (R x))"

locale kernel =
 fixes C :: env and E :: tel and R :: "nat \<Rightarrow> nat" and v :: valn
begin
abbreviation P where "P \<equiv> pt C E R v"
definition equation where "equation a b \<longleftrightarrow> (\<exists>G T. P G a T \<and> P G b T)"
definition typedE where "typedE es \<longleftrightarrow> (\<forall>(a,b)\<in>set es. equation a b)"
lemma te_simps[simp]:
 "typedE []" "typedE ((a,b)#es) \<longleftrightarrow> equation a b \<and> typedE es"
 "typedE (es@ds) \<longleftrightarrow> typedE es \<and> typedE ds" by (auto simp: typedE_def)

lemma pt_move:
 "P G t T \<Longrightarrow> within (\<lambda>i. H (runP p i)=G i) (denote v t) \<Longrightarrow> P H (moveP p t) T"
proof (induction arbitrary:H p rule:pt.induct)
 case (ph G q x)
 have h: "within (\<lambda>i. H (runP p (runP q i))=G (runP q i) \<and> G (runP q i)=formal E x i) (v x)"
   using ph by (simp add: within_and within_ren comp_def)
 show ?case by (simp, rule pt.ph,rule within_mono[OF h]) auto
next
 case (pa u G A B a) show ?case by (simp only:moveP.simps,rule pt.pa[where A=A],use pa.hyps in simp,rule pa.IH(1),use pa.prems in simp,rule pa.IH(2),use pa.prems in simp)
qed (auto simp:allow_shift intro:pt.intros,metis pt.pi)
lemma pt_replace:
 assumes a:"P (formal E x) b (Atom (R x))" "denote v b=v x"
 shows "P G t T \<Longrightarrow> P G (replaceP [(x,b)] t) T"
proof (induction rule:pt.induct)
 case (ph G q y)
 then show ?case using pt_move[OF a(1),of G q] by (cases "x=y") (auto simp:a(2) intro:pt.ph)
qed (auto intro:pt.intros head_rep)
lemma pt_denote:
 "P G t T \<Longrightarrow> (\<And>x. x\<in>varsP t \<Longrightarrow> ot C K R (formal E x) (v x) (Atom (R x))) \<Longrightarrow>
  ot C K R G (denote v t) T"
 by (induction rule:pt.induct) (auto intro:ot.intros ot_ren)
lemma same_head:
 "P G a A \<Longrightarrow> P G b B \<Longrightarrow> headP a \<Longrightarrow> headP b \<Longrightarrow> denote v a=denote v b \<Longrightarrow> A=B"
proof (induction arbitrary:b B rule:pt.induct)
 case (pa f G A B a)
 from pa.prems(1) show ?case using pa.prems(3,4) pa.hyps(1) pa.IH(1)
   by (cases rule:pt.cases) (auto dest!: pa.IH(1)[OF _ pa.hyps(1)])
qed (auto elim:pt.cases)

lemma app_pass: assumes h: "equation (Patterns.App a b) (Patterns.App c d)" "denote v a=denote v c"
 shows "equation a c \<and> equation b d"
proof -
 obtain G T where t: "P G (Patterns.App a b) T" "P G (Patterns.App c d) T"
   using h unfolding equation_def by blast
 obtain A where l: "headP a" "P G a (Arr A T)" "P G b A" using t(1) by (cases rule:pt.cases) auto
 obtain B where r: "headP c" "P G c (Arr B T)" "P G d B" using t(2) by (cases rule:pt.cases) auto
 have "A=B" using same_head[OF l(2) r(2) l(1) r(1)] h(2) by simp
 then show ?thesis using l r unfolding equation_def by blast
qed
lemma abs_pass: "equation (Patterns.Abs a) (Patterns.Abs b) \<Longrightarrow> equation a b"
 unfolding equation_def apply (elim exE conjE)
 subgoal for G T
 proof -
  assume a:"P G (Patterns.Abs a) T" and b:"P G (Patterns.Abs b) T"
  obtain A B where l:"T=Arr A B" "P (G\<langle>0:A\<rangle>) a B" using a by (cases rule:pt.cases) auto
  have "P (G\<langle>0:A\<rangle>) b B" using b l(1) by (cases rule:pt.cases) auto
  then show ?thesis using l(2) by blast
 qed done
lemma typed_pass:
 "inspect a b=Pass ds \<Longrightarrow> equation a b \<Longrightarrow> denote v a=denote v b \<Longrightarrow> typedE ds"
 by (induction a b rule:inspect.induct) (auto simp:orient_def split:if_splits dest: app_pass abs_pass)
lemma typed_hole:
 "equation (Hole x p) b \<Longrightarrow> denote v (Hole x p)=denote v b \<Longrightarrow>
  P (formal E x) (moveP (flipP p) b) (Atom (R x))"
 unfolding equation_def
 apply (elim exE conjE)
 apply (erule pt.cases)
 apply (auto)
 subgoal for G
   apply (rule pt_move,assumption)
   apply (erule subst)
   by (auto simp:within_ren comp_def intro:within_mono)
 done
lemma ass_shape: "inspect a b=Assign x t \<Longrightarrow> (\<exists>p. a=Hole x p \<and> t=moveP (flipP p) b) \<or> (\<exists>p. b=Hole x p \<and> t=moveP (flipP p) a)"
 by (induction a b rule:inspect.induct) (auto simp only:inspect.simps orient_def plan.inject plan.distinct split:if_splits)
lemma eq_rev: "equation a b \<Longrightarrow> equation b a" unfolding equation_def by blast
lemma typed_assign:
 "inspect a b=Assign x t \<Longrightarrow> equation a b \<Longrightarrow> denote v a=denote v b \<Longrightarrow>
  P (formal E x) t (Atom (R x))"
 by (drule ass_shape, elim disjE exE conjE, hypsubst,rule typed_hole,assumption,assumption,hypsubst, rule typed_hole,rule eq_rev, assumption,rule sym,assumption)
lemma typed_rewrite:
 "P (formal E x) t (Atom (R x)) \<Longrightarrow> denote v t=v x \<Longrightarrow> typedE es \<Longrightarrow> typedE (rewriteE x t es)"
 by (induction es rule:varsE.induct) (auto simp:rewriteE_def equation_def intro:pt_replace)
lemma narrow_yes:
 "narrow x F ans=Yes s M \<Longrightarrow> \<exists>L. ans=Yes s L"
 by (cases ans) (auto split:option.splits)
lemma record_yes: "recordB x t ans=Yes s M \<Longrightarrow> \<exists>r. ans=Yes r M \<and> s=(x,replaceP r t)#r"
 by (cases ans) auto
abbreviation valid where "valid K x \<equiv> ot C K R (formal E x) (v x) (Atom (R x))"
lemma solve_typed:
 "solve es=Yes s M \<Longrightarrow> satisfies v es \<Longrightarrow> typedE es \<Longrightarrow> varsE es \<subseteq> A \<Longrightarrow>
 (\<forall>x\<in>A - set (map fst s). valid K x) \<Longrightarrow> (\<forall>x\<in>A. valid K x)"
proof (induction es arbitrary:A s M rule: solve.induct)
 case 1 then show ?case by simp
next
 case (2 a b es)
 note allfacts = 2
 note ih = allfacts(1-3)
 note h = allfacts(4-8)
 have q: "equation a b" "typedE es" "denote v a=denote v b" "satisfies v es" using h by auto
 have m: "meaning v (inspect a b)" using q(3) by (simp add:inspect_eq)
 show ?case
 proof (cases "inspect a b")
  case Reject then show ?thesis using m by simp
 next
  case (Pass ds)
  have f: "solve (ds@es)=Yes s M" using h(1) by (simp only:solve.simps Pass plan.simps)
  show ?thesis by (rule ih(1)[OF Pass f _ _ _ h(5)])
    (use pass_smaller[OF Pass] h(4) typed_pass[OF Pass q(1,3)] m q in \<open>auto simp:Pass\<close>)
 next
  case (Same x p r)
  obtain L where "solve es=Yes s L" using narrow_yes h(1) by (simp only:solve.simps Same plan.simps,blast)
  then show ?thesis by (rule ih(2)[OF Same _ q(4,2) _ h(5)]) (use h(4) in auto)
 next
  case (Assign x t)
  have z: "denote v t=v x" using m Assign by simp
  have tz: "P (formal E x) t (Atom (R x))" by (rule typed_assign[OF Assign q(1,3)])
  obtain r where r: "solve (rewriteE x t es)=Yes r M" "s=(x,replaceP r t)#r"
    using record_yes h(1) by (simp only:solve.simps Assign plan.simps,blast)
  have less: "varsP t \<subseteq> A-{x}" "varsE es \<subseteq> A" using assign_smaller[OF Assign] h(4) by auto
  have sub: "\<forall>y\<in>A-{x}. valid K y"
   apply (rule ih(3)[OF Assign r(1) _ typed_rewrite[OF tz z q(2)]])
   using q(4) apply (simp add:sat_rewrite z)
   using less vars_rewrite[of x t es] apply blast
   using r(2) h(5) by auto
  have "ot C K R (formal E x) (denote v t) (Atom (R x))" by (rule pt_denote[OF tz]) (use less sub in blast)
  then show ?thesis using sub z by auto
 qed
qed
end

lemma finished:
 "miller ar es=Yes s M \<Longrightarrow> \<exists>L. solve es=Yes s L"
 unfolding miller_def
 apply (cases "solve es",simp)
 subgoal for r N by (cases "trim (scopeM ar) (map fst r) (Yes r N)") (auto dest:trim_keys) done
theorem typed_mgu:
 fixes E :: tel and s :: binds and M :: mask
 defines "u \<equiv> mgu (arity E) s M"
 assumes ok:"miller (arity E) es=Yes s M" and t:"kernel.typedE C E R u es"
 shows "ot C (residual E M) R (formal E x) (u x) (Atom (R x))"
proof -
 obtain L where l: "solve es=Yes s L" using finished[OF ok] by blast
 have sat:"satisfies u es" using mgu_solves[OF ok] unfolding solution_def u_def by simp
 have free: "\<forall>i\<in>UNIV - set (map fst s). ot C (residual E M) R (formal E i) (u i) (Atom (R i))"
   unfolding u_def mgu_def by (auto simp:outside genericV_def simp:residual_def intro:ot.opm)
 show ?thesis using kernel.solve_typed[OF l sat t subset_UNIV free] by blast
qed
end
