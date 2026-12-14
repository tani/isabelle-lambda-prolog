theory Solve imports Patterns begin

datatype answer = No | Yes binds mask

fun good :: "(valn \<Rightarrow> bool) \<Rightarrow> answer \<Rightarrow> bool" where
 "good R No = (\<forall>v. \<not>R v)"
| "good R (Yes s M) = ((\<forall>v. R v \<longrightarrow> admiss M v \<and> applyS s v=v) \<and>
                      (\<forall>v. admiss M v \<longrightarrow> R (applyS s v)))"

definition meetM :: "mask \<Rightarrow> mask \<Rightarrow> mask" where
 "meetM M N = (\<lambda>x i. M x i \<and> N x i)"
definition topM :: mask where "topM = (\<lambda>_ _. True)"
lemma meet_iff [simp]: "admiss (meetM M N) w \<longleftrightarrow> admiss M w \<and> admiss N w"
 by (auto simp: meetM_def admiss_def within_and)
lemma top_iff [simp]: "admiss topM w" by (simp add: topM_def admiss_def)

fun permit :: "(nat \<Rightarrow> bool) \<Rightarrow> pat \<Rightarrow> mask option" where
 "permit P (Con c) = Some topM"
| "permit P (Ind i) = (if P i then Some topM else None)"
| "permit P (Abs t) = permit (allow P) t"
| "permit P (App a b) = (case permit P a of None \<Rightarrow> None | Some M \<Rightarrow>
       map_option (meetM M) (permit P b))"
| "permit P (Hole x r) = Some (topM(x:=P \<circ> runP r))"

lemma one_mask: "admiss (topM(x:=Q)) w \<longleftrightarrow> within Q (w x)"
 by (auto simp: admiss_def topM_def split: if_splits)
lemma permit_ok:
 "within P (denote w t) \<longleftrightarrow> (case permit P t of None \<Rightarrow> False | Some M \<Rightarrow> admiss M w)"
 by (induction t arbitrary: P) (auto simp: one_mask within_ren split: option.splits if_splits)

fun narrow :: "nat \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow> answer \<Rightarrow> answer" where
 "narrow x P No = No"
| "narrow x P (Yes s M) =
     (case permit P (atS s x) of None \<Rightarrow> No | Some N \<Rightarrow> Yes s (meetM M N))"

lemma narrow_good:
 assumes g: "good R a"
 shows "good (\<lambda>v. R v \<and> within P (v x)) (narrow x P a)"
proof (cases a)
 case No then show ?thesis using g by simp
next
 case (Yes s M)
 have h: "\<And>w. within P (applyS s w x) \<longleftrightarrow>
       (case permit P (atS s x) of None \<Rightarrow> False | Some N \<Rightarrow> admiss N w)"
   by (simp add: applyS_def permit_ok)
 show ?thesis using g h unfolding Yes by (cases "permit P (atS s x)") (auto, metis+)
qed

fun recordB :: "nat \<Rightarrow> pat \<Rightarrow> answer \<Rightarrow> answer" where
 "recordB x t No = No"
| "recordB x t (Yes s M) = Yes ((x,replaceP s t)#s) M"

lemma apply_record:
 "applyS ((x,replaceP s t)#s) w = (applyS s w)(x:=denote (applyS s w) t)"
 by (rule ext, rename_tac i, case_tac "i=x") (auto simp: applyS_def)

lemma record_good:
 assumes h: "x \<notin> varsP t"
 and g: "good (\<lambda>v. satisfies v (rewriteE x t es)) a"
 shows "good (\<lambda>v. v x=denote v t \<and> satisfies v es) (recordB x t a)"
proof -
 have eq: "\<And>v. v x=denote v t \<Longrightarrow> v(x:=denote v t)=v" by auto
 have f: "\<And>v. v x=denote v t \<Longrightarrow> satisfies v es \<Longrightarrow> satisfies v (rewriteE x t es)"
   by (simp add: sat_rewrite eq)
 show ?thesis
 proof (cases a)
   case No then show ?thesis using g f by auto
 next
   case (Yes s M)
   have a1: "\<And>v. v x=denote v t \<Longrightarrow> satisfies v es \<Longrightarrow> admiss M v \<and> applyS s v=v"
     using f g unfolding Yes by auto
   have a2: "\<And>w. admiss M w \<Longrightarrow> satisfies ((applyS s w)(x:=denote (applyS s w) t)) es"
     using g unfolding Yes by (simp add: sat_rewrite)
   show ?thesis unfolding Yes
     by (auto simp: apply_record unused[OF h] intro: a2 dest: a1) (metis a1 eq)
 qed
qed
datatype plan = Reject | Pass problem | Same nat permu permu | Assign nat pat
definition orient :: "nat \<Rightarrow> permu \<Rightarrow> pat \<Rightarrow> plan" where
 "orient x p t = (if x \<in> varsP t then Reject else Assign x (moveP (flipP p) t))"

fun inspect :: "pat \<Rightarrow> pat \<Rightarrow> plan" where
 "inspect (Hole x r) (Hole y q) =
   (if x=y then Same x r q else orient x r (Hole y q))"
| "inspect (Hole x r) b = orient x r b"
| "inspect a (Hole x r) = orient x r a"
| "inspect (Ind i) (Ind j) = (if i=j then Pass [] else Reject)"
| "inspect (Con i) (Con j) = (if i=j then Pass [] else Reject)"
| "inspect (Abs t) (Abs u) = Pass [(t,u)]"
| "inspect (App a b) (App c d) = Pass [(a,c),(b,d)]"
| "inspect _ _ = Reject"

fun meaning :: "valn \<Rightarrow> plan \<Rightarrow> bool" where
 "meaning v Reject = False"
| "meaning v (Pass es) = satisfies v es"
| "meaning v (Same x p q) = within (\<lambda>i. runP p i = runP q i) (v x)"
| "meaning v (Assign x t) = (v x=denote v t)"

lemma inverse_iff:
 "a=ren (runP (flipP p)) b \<longleftrightarrow> ren (runP p) a = b"
 by (metis ren_cancel ren_cancel2)
lemma orient_eq:
 assumes "\<And>q. t \<noteq> Hole x q"
 shows "meaning v (orient x p t) \<longleftrightarrow> ren (runP p) (v x) = denote v t"
 using proper_occurs[OF _ assms, of p v] by (auto simp: orient_def inverse_iff)
lemma inspect_eq:
 "meaning v (inspect a b) \<longleftrightarrow> denote v a = denote v b"
 by (induction a b rule: inspect.induct)
    (auto simp: orient_eq ren_equal split: if_splits)

fun varsE :: "problem \<Rightarrow> nat set" where
 "varsE [] = {}"
| "varsE ((a,b)#es) = varsP a \<union> varsP b \<union> varsE es"
fun mass :: "problem \<Rightarrow> nat" where
 "mass [] = 0"
| "mass ((a,b)#es) = Suc (size a + size b + mass es)"
lemma vars_app [simp]: "varsE (a@b) = varsE a \<union> varsE b"
 by (induction a rule: varsE.induct) auto
lemma mass_app [simp]: "mass (a@b) = mass a + mass b"
 by (induction a rule: mass.induct) auto
lemma finiteP [simp]: "finite (varsP a)" by (induction a) auto
lemma finiteE [simp]: "finite (varsE es)" by (induction es rule: varsE.induct) auto
lemma vars_move [simp]: "varsP (moveP r a) = varsP a"
 by (induction a arbitrary: r) auto
lemma vars_replace: "varsP (replaceP [(x,t)] a) \<subseteq> (varsP a - {x}) \<union> varsP t"
 by (induction a) auto
lemma vars_rewrite: "varsE (rewriteE x t es) \<subseteq> (varsE es - {x}) \<union> varsP t"
proof (induction es rule: varsE.induct)
 case 1 then show ?case by (simp add: rewriteE_def)
next
 case (2 a b es)
 note ih = 2
 then show ?case using vars_replace[of x t a] vars_replace[of x t b]
   by (auto simp: rewriteE_def)
qed

lemma pass_smaller:
 "inspect a b = Pass ds \<Longrightarrow> varsE ds \<subseteq> varsP a \<union> varsP b \<and> mass ds \<le> size a + size b"
 by (induction a b rule: inspect.induct) (auto simp: orient_def split: if_splits)

lemma assign_smaller:
 "inspect a b = Assign x t \<Longrightarrow>
     x \<in> varsP a \<union> varsP b \<and> varsP t \<subseteq> varsP a \<union> varsP b \<and> x \<notin> varsP t"
 by (induction a b rule: inspect.induct) (auto simp: orient_def split: if_splits)

lemma assign_less:
 assumes "inspect a b = Assign x t"
 shows "card (varsE (rewriteE x t es)) < card (varsE ((a,b)#es))"
 apply (rule psubset_card_mono[OF finiteE])
 using assign_smaller[OF assms] vars_rewrite[of x t es] by auto

lemma lexstep:
 assumes "varsE xs \<subseteq> varsE ys" "mass xs < mass ys"
 shows "(xs,ys) \<in> measures [\<lambda>es. card (varsE es), mass]"
proof -
 have "card (varsE xs) \<le> card (varsE ys)" by (rule card_mono[OF finiteE assms(1)])
 with assms(2) show ?thesis by (auto simp: le_less)
qed
lemma lexcard:
 "card (varsE xs) < card (varsE ys) \<Longrightarrow> (xs,ys) \<in> measures [\<lambda>es. card (varsE es), mass]"
 by simp
function solve :: "problem \<Rightarrow> answer" where
 "solve [] = Yes [] topM"
| "solve ((a,b)#es) = (case inspect a b of
    Reject \<Rightarrow> No
  | Pass ds \<Rightarrow> solve (ds@es)
  | Same x p q \<Rightarrow> narrow x (\<lambda>i. runP p i = runP q i) (solve es)
  | Assign x t \<Rightarrow> recordB x t (solve (rewriteE x t es)))"
 by pat_completeness auto
termination
 apply (relation "measures [\<lambda>es. card (varsE es), mass]")
 apply (rule wf_measures)
 subgoal for a b es ds
   apply (rule lexstep) using pass_smaller[of a b ds] by auto
 subgoal by (rule lexstep) auto
 subgoal by (rule lexcard, rule assign_less, assumption)
 done

theorem solve_good: "good (\<lambda>v. satisfies v es) (solve es)"
proof (induction es rule: solve.induct)
 case 1
 have h: "\<And>v. applyS [] v = v" by (rule ext) (simp add: applyS_def)
 show ?case by (simp add: h)
next
 case (2 a b es)
 note ih = 2
 have rep: "\<And>v. satisfies v ((a,b)#es) \<longleftrightarrow> meaning v (inspect a b) \<and> satisfies v es"
   by (simp add: inspect_eq)
 show ?case
 proof (cases "inspect a b")
   case Reject then show ?thesis by (simp only: rep solve.simps Reject plan.simps meaning.simps good.simps, simp)
 next
   case (Pass ds)
   show ?thesis using ih(1)[OF Pass]
     by (simp only: rep solve.simps(2) Pass plan.simps meaning.simps sat_append)
 next
   case (Same x p q)
   show ?thesis using narrow_good[OF ih(2)[OF Same], of "\<lambda>i. runP p i = runP q i" x]
     by (simp only: rep solve.simps(2) Same plan.simps meaning.simps conj_commute)
 next
   case (Assign x t)
   have no: "x \<notin> varsP t" using assign_smaller[OF Assign] by simp
   show ?thesis using record_good[OF no ih(3)[OF Assign]]
     by (simp only: rep solve.simps(2) Assign plan.simps meaning.simps)
 qed
qed

fun trim :: "mask \<Rightarrow> nat list \<Rightarrow> answer \<Rightarrow> answer" where
 "trim B [] a = a"
| "trim B (x#xs) a = narrow x (B x) (trim B xs a)"

lemma trim_good:
 assumes g: "good R a"
 shows "good (\<lambda>v. R v \<and> (\<forall>x\<in>set xs. within (B x) (v x))) (trim B xs a)"
proof (induction xs)
 case Nil then show ?case using g by simp
next
 case (Cons x xs)
 show ?case using narrow_good[OF Cons.IH, of "B x" x]
   by (simp add: conj_ac)
qed
lemma trim_keys: "trim B xs (Yes s M) = Yes t N \<Longrightarrow> t=s"
proof (induction xs arbitrary: N)
 case Nil then show ?case by simp
next
 case (Cons x xs) then show ?case by (cases "trim B xs (Yes s M)") (auto split: option.splits)
qed
lemma atS_other: "x \<notin> set (map fst s) \<Longrightarrow> atS s x = Hole x IdP"
 by (induction s) auto
lemma outside: "x \<notin> set (map fst s) \<Longrightarrow> applyS s w x = w x"
 by (simp add: atS_other applyS_def)

fun seal :: "mask \<Rightarrow> answer \<Rightarrow> answer" where
 "seal B No = No"
| "seal B (Yes s M) = Yes s (meetM B M)"
fun finish :: "mask \<Rightarrow> answer \<Rightarrow> answer" where
 "finish B No = No"
| "finish B (Yes s M) = seal B (trim B (map fst s) (Yes s M))"

lemma finish_good:
 assumes g: "good R a"
 shows "good (\<lambda>v. admiss B v \<and> R v) (finish B a)"
proof (cases a)
 case No then show ?thesis using g by simp
next
 case (Yes s M)
 let ?xs = "map fst s"
 let ?T = "trim B ?xs (Yes s M)"
 have h: "good (\<lambda>v. R v \<and> (\<forall>x\<in>set ?xs. within (B x) (v x))) ?T"
   using g unfolding Yes by (rule trim_good)
 have d: "\<And>v. admiss B v \<Longrightarrow> \<forall>x\<in>set ?xs. within (B x) (v x)"
   by (simp add: admiss_def)
 show ?thesis
 proof (cases ?T)
   case No then show ?thesis using h d unfolding Yes by auto
 next
   case (Yes t N)
   have eq: "t=s" using trim_keys[OF Yes] .
   have a1: "\<And>v. admiss B v \<Longrightarrow> (\<forall>x\<in>set ?xs. within (B x) (applyS t v x)) \<Longrightarrow>
                      admiss B (applyS t v)"
     unfolding admiss_def eq using outside[of _ s] by metis
   show ?thesis using h d a1 unfolding \<open>a=Yes s M\<close> finish.simps Yes seal.simps
     by (auto simp only: good.simps meet_iff; blast)
 qed
qed

definition miller :: "(nat \<Rightarrow> nat) \<Rightarrow> problem \<Rightarrow> answer" where
 "miller ar es = finish (scopeM ar) (solve es)"
theorem miller_spec: "good (solution ar es) (miller ar es)"
 unfolding solution_def[abs_def] miller_def by (rule finish_good[OF solve_good])

theorem factors:
 assumes "miller ar es = Yes s M" and "solution ar es v"
 shows "admiss M v \<and> v = applyS s v"
 using miller_spec[of ar es] assms by auto
theorem sound:
 assumes "miller ar es = Yes s M" and "admiss M w"
 shows "solution ar es (applyS s w)"
 using miller_spec[of ar es] assms by auto
theorem most_general:
 assumes "miller ar es = Yes s M"
 shows "principal ar es s M"
 unfolding principal_def instanceOf_def using factors[OF assms] sound[OF assms] by metis
theorem complete:
 assumes "solution ar es v"
 shows "\<exists>s M. miller ar es = Yes s M \<and> principal ar es s M"
 using miller_spec[of ar es] assms most_general by (cases "miller ar es") auto
end
