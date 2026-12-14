theory Reify imports Solve begin

definition coords :: "(nat \<Rightarrow> nat) \<Rightarrow> mask \<Rightarrow> nat \<Rightarrow> nat list" where
 "coords ar M x = filter (M x) [0..<ar x]"
definition genericV :: "(nat \<Rightarrow> nat) \<Rightarrow> mask \<Rightarrow> valn" where
 "genericV ar M = (\<lambda>x. Par x (coords ar M x))"
definition mgu :: "(nat \<Rightarrow> nat) \<Rightarrow> binds \<Rightarrow> mask \<Rightarrow> valn" where
 "mgu ar s M = applyS s (genericV ar M)"

fun fetch :: "nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat" where
 "fetch (i#js0) (j#js) k = (if i=k then j else fetch js0 js k)"
| "fetch _ _ _ = 0"
lemma fetch_map:
 "k \<in> set js0 \<Longrightarrow> fetch js0 (map f js0) k = f k"
 by (induction js0) auto

fun plug :: "(nat \<Rightarrow> nat) \<Rightarrow> mask \<Rightarrow> valn \<Rightarrow> obj \<Rightarrow> obj" where
 "plug ar M w (Co c) = Co c"
| "plug ar M w (Ix i) = Ix i"
| "plug ar M w (Ap t u) = Ap (plug ar M w t) (plug ar M w u)"
| "plug ar M w (Lam t) = Lam (plug ar M w t)"
| "plug ar M w (Par x js) = ren (fetch (coords ar M x) js) (w x)"

lemma within_mono:
 "within P t \<Longrightarrow> (\<And>i. P i \<Longrightarrow> Q i) \<Longrightarrow> within Q t"
proof (induction t arbitrary: P Q)
 case (Lam t)
 then show ?case by (simp, intro Lam.IH[of "allow P" "allow Q"], simp, rename_tac i, case_tac i, auto)
qed auto

lemma generic_admiss: "admiss M (genericV ar M)"
 by (simp add: admiss_def genericV_def coords_def)
lemma plug_denote:
 assumes a: "admiss M w" and b: "admiss (scopeM ar) w"
 shows "plug ar M w (denote (genericV ar M) t) = denote w t"
proof (induction t)
 case (Hole x p)
 have w: "within (\<lambda>i. i\<in>set (coords ar M x)) (w x)"
   using a b unfolding admiss_def scopeM_def coords_def by (simp add: within_and)
 show ?case
   apply (simp only: denote.simps genericV_def ren.simps plug.simps ren_equal)
   apply (rule within_mono[OF w])
   by (rule fetch_map)
qed auto

theorem mgu_solves:
 "miller ar es = Yes s M \<Longrightarrow> solution ar es (mgu ar s M)"
 unfolding mgu_def by (rule sound[OF _ generic_admiss])
theorem mgu_factorization:
 assumes ok: "miller ar es = Yes s M" and v: "solution ar es v"
 shows "\<exists>w. admiss M w \<and> admiss (scopeM ar) w \<and> (\<forall>x. v x = plug ar M w (mgu ar s M x))"
proof -
 have f: "admiss M v \<and> v=applyS s v" by (rule factors[OF ok v])
 have b: "admiss (scopeM ar) v" using v unfolding solution_def by simp
 have h: "\<And>x. plug ar M v (mgu ar s M x) = v x"
   unfolding mgu_def applyS_def
   by (subst plug_denote[OF conjunct1[OF f] b], metis applyS_def f)
 show ?thesis using f b h by (intro exI[of _ v]) auto
qed
theorem failure_iff: "miller ar es=No \<longleftrightarrow> (\<not>(\<exists>v. solution ar es v))"
 by (cases "miller ar es") (auto dest: complete mgu_solves)
end
