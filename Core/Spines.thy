theory Spines imports Patterns begin

text \<open>Extension of every injective spine to a total permutation.
  Swapping its first element to zero leaves a positive tail.\<close>
definition stepD :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
 "stepD a = (\<lambda>i. runP (Sw 0 a) i - 1)"
lemma stepD_Suc:
 "i\<noteq>a \<Longrightarrow> Suc (stepD a i) = runP (Sw 0 a) i"
 by (auto simp: stepD_def)
lemma stepD_back:
 "i\<noteq>a \<Longrightarrow> runP (Sw 0 a) (Suc (stepD a i)) = i"
 by (metis stepD_Suc flip_left flipP.simps(2))
lemma dist_stepD:
 assumes "distinct (a#xs)"
 shows "distinct (map (stepD a) xs)"
 using assms unfolding distinct_map by (auto simp: inj_on_def, metis stepD_back)

fun extendP :: "nat list \<Rightarrow> permu" where
 "extendP [] = IdP"
| "extendP (a#xs) = SeqP (Sw 0 a) (Up (extendP (map (stepD a) xs)))"

theorem spine_correct:
 "distinct xs \<Longrightarrow> i<length xs \<Longrightarrow> runP (extendP xs) i = xs!i"
proof (induction xs arbitrary: i rule: extendP.induct)
 case 1 then show ?case by simp
next
 case (2 a xs)
 have h: "\<And>j. j<length xs \<Longrightarrow> runP (extendP (map (stepD a) xs)) j = stepD a (xs!j)"
   using 2 dist_stepD by (metis length_map nth_map)
 show ?case
 proof (cases i)
   case 0 then show ?thesis by simp
 next
   case (Suc j)
   have j: "j<length xs" "xs!j\<noteq>a" using 2 Suc by auto
   show ?thesis unfolding Suc extendP.simps runP.simps(3,4) comp_apply up.simps
     by (simp only: h[OF j(1)] stepD_back[OF j(2)] nth_Cons_Suc)
 qed
qed
end
