theory Search imports Operational begin
type_synonym answer = "types \<times> pool \<times> tel \<times> sub"
definition finish :: "env \<Rightarrow> types \<Rightarrow> pool \<Rightarrow> answer list" where
 "finish C Z Q = (case backend C Z Q of YesMGU r \<Rightarrow> [(Z,Q,r)] | _ \<Rightarrow> [])"
lemma finished[simp]:
 "(W,R,K,m) \<in> set (finish C Z Q) \<longleftrightarrow> W=Z \<and> R=Q \<and> backend C Z Q=YesMGU (K,m)"
 by (auto simp:finish_def split:verdict.splits)
fun naive :: "nat \<Rightarrow> env \<Rightarrow> state \<Rightarrow> answer list" where
 "naive 0 C c=[]"
| "naive (Suc n) C (St Z Q gs) = (if gs=[] then finish C Z Q
      else concat (map (naive n C) (step C (St Z Q gs))))"
lemma naive_sound:
 "(Z,Q,K,m)\<in>set (naive n C c) \<Longrightarrow> (move C)\<^sup>*\<^sup>* c (St Z Q []) \<and> backend C Z Q=YesMGU (K,m)"
 by (induction n C c rule:naive.induct)
    (auto split:if_splits intro:converse_rtranclp_into_rtranclp step_sound)
definition eventuallyIn where
 "eventuallyIn C c r \<longleftrightarrow> (\<exists>k. \<forall>n\<ge>k. r\<in>set (naive n C c))"
lemma lift_search:
 assumes a:"move C c v" and b:"eventuallyIn C v r"
 shows "eventuallyIn C c r"
proof -
 obtain k where k:"\<forall>n\<ge>k. r\<in>set (naive n C v)" using b unfolding eventuallyIn_def by blast
 obtain Z Q gs where h:"c=St Z Q gs" by (cases c) auto
 have g:"v\<in>set (step C c)" by (rule step_complete[OF a])
 have ne:"gs\<noteq>[]" using g h by auto
 show ?thesis unfolding eventuallyIn_def
 proof (intro exI[of _ "Suc k"] allI impI)
  fix n assume "Suc k \<le> n"
  then obtain j where j:"n=Suc j" "k\<le>j" by (cases n) auto
  show "r\<in>set (naive n C c)" using g k[rule_format,OF j(2)] by (auto simp:h ne j)
 qed
qed
lemma naive_complete:
 assumes r:"(move C)\<^sup>*\<^sup>* c (St Z Q [])" and b:"backend C Z Q=YesMGU (K,m)"
 shows "eventuallyIn C c (Z,Q,K,m)"
 using r
 by (induction rule:converse_rtranclp_induct)
   (unfold eventuallyIn_def, rule exI[of _ 1],intro allI impI,rename_tac n,case_tac n,auto simp:b intro:lift_search[unfolded eventuallyIn_def])
definition executeNaive where
 "executeNaive n C P X g=(if typecheck C P X g then naive n C (initial P X g) else [])"

abbreviation principalFor where
 "principalFor C Z Q K m \<equiv> rawMGU meta C (doms Z) (results Z) (map eraseEq Q) K m"
theorem interpreter_sound:
 "(Z,Q,K,m)\<in>set(executeNaive n C P X g) \<Longrightarrow> proves C P X g Z Q \<and> principalFor C Z Q K m"
 by (auto simp:executeNaive_def typecheck_iff proves_def split:if_splits dest:naive_sound backend_ok)
theorem interpreter_complete:
 assumes h:"proves C P X g Z Q"
 shows "\<exists>K m k. principalFor C Z Q K m \<and> (\<forall>n\<ge>k. (Z,Q,K,m)\<in>set (executeNaive n C P X g))"
proof -
 obtain K m where b:"backend C Z Q=YesMGU (K,m)"
  using backend_complete h unfolding proves_def by (metis prod.exhaust)
 have r:"eventuallyIn C (initial P X g) (Z,Q,K,m)" using h b unfolding proves_def by (blast intro:naive_complete)
 show ?thesis using backend_ok[OF b] h r unfolding proves_def eventuallyIn_def executeNaive_def typecheck_iff
   by (auto; blast)
qed
end
