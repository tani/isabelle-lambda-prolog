theory Unified imports Reporting Preservation begin
theorem wam_sound:
 "(Z,Q,K,m)\<in>set(executeWam n C P X g) \<Longrightarrow> proves C P X g Z Q \<and> principalFor C Z Q K m"
 unfolding identical by (rule interpreter_sound)
theorem wam_complete:
 "proves C P X g Z Q \<Longrightarrow> \<exists>K m k. principalFor C Z Q K m \<and> (\<forall>n\<ge>k. (Z,Q,K,m)\<in>set (executeWam n C P X g))"
 unfolding identical by (rule interpreter_complete)

theorem end_to_end_iff:
 "proves C P X g Z Q \<longleftrightarrow> (\<exists>n K m. (Z,Q,K,m)\<in>set (executeNaive n C P X g) \<and>
                         (Z,Q,K,m)\<in>set (executeWam n C P X g))"
 unfolding identical using interpreter_sound interpreter_complete by (meson order_refl)

theorem end_to_end_factor:
 "proves C P X g Z Q \<Longrightarrow> solves C Z Q H s \<Longrightarrow>
  \<exists>K m k d. principalFor C Z Q K m \<and> substitution meta K (results Z) H d \<and>
     (\<forall>i. s i \<simeq> parS 0 d (m i)) \<and>
     (\<forall>n\<ge>k. (Z,Q,K,m)\<in>set(executeNaive n C P X g) \<and> (Z,Q,K,m)\<in>set(executeWam n C P X g))"
 unfolding identical using interpreter_complete[of C P X g Z Q] unfolding rawMGU_def by blast
definition visible :: "types \<Rightarrow> sub \<Rightarrow> dB list" where
 "visible X m=map (\<lambda>i. normalize (m (meta i))) [0..<length X]"
fun varsOf where "varsOf (St Z Q gs)=Z"
lemma growing:
 "move C s v \<Longrightarrow> \<exists>Y. varsOf v=varsOf s@Y"
 by (induction rule:move.induct) (auto simp:extend_def)
lemma prefix:
 "(move C)\<^sup>*\<^sup>* s v \<Longrightarrow> \<exists>Y. varsOf v=varsOf s@Y"
proof (induction rule:rtranclp_induct)
 case base then show ?case by simp
next
 case (step a b)
 then show ?case using growing[OF step.hyps(2)] by (metis append_assoc)
qed
theorem visible_typed:
 assumes h:"proves C P X g Z Q" and a:"principalFor C Z Q K m" and i:"i<length X"
 shows "sig meta C K (results Z) \<turnstile> (visible X m)!i : X!i \<and> (visible X m)!i=nf (m (meta i))"
proof -
 obtain Y where z:"Z=X@Y" using prefix[of C "initial P X g" "St Z Q []"] h by (auto simp:initial_def proves_def)
 have w:"world C Z (meta i)=X!i" using i by (simp add:z world_meta nth_append)
 have s:"solves C Z Q (sig meta C K (results Z)) m" using a by (simp add:rawMGU_def target_agrees)
 have t:"sig meta C K (results Z) \<turnstile> m (meta i) : X!i" using sol_type[OF s,of "meta i"] w by simp
 show ?thesis by (simp add:visible_def i normalize_correct[OF t] nf_typed[OF t])
qed
theorem visible_factor:
 assumes h:"proves C P X g Z Q" and u:"solves C Z Q H s"
 shows "\<exists>K m k d. substitution meta K (results Z) H d \<and>
  (\<forall>i<length X. s (meta i) \<simeq> parS 0 d (visible X m ! i)) \<and>
  (\<forall>n\<ge>k. (Z,Q,K,m)\<in>set(executeNaive n C P X g) \<and> (Z,Q,K,m)\<in>set(executeWam n C P X g))"
proof -
 obtain K m k d where p:"principalFor C Z Q K m" and d:"substitution meta K (results Z) H d"
  and f:"\<forall>i. s i \<simeq> parS 0 d (m i)" and r:"\<forall>n\<ge>k. (Z,Q,K,m)\<in>set(executeNaive n C P X g) \<and>
   (Z,Q,K,m)\<in>set(executeWam n C P X g)" using end_to_end_factor[OF h u] by blast
 have t:"solves C Z Q (sig meta C K (results Z)) m" using p by (simp add:rawMGU_def target_agrees)
 have v:"\<forall>i<length X. s (meta i) \<simeq> parS 0 d (visible X m ! i)"
 proof (intro allI impI)
  fix i assume a:"i<length X"
  show "s (meta i) \<simeq> parS 0 d (visible X m ! i)"
   unfolding conjunct2[OF visible_typed[OF h p a]] by (rule cv_trans[OF f[rule_format]],rule par_cv[OF sol_nf[OF t]])
 qed
 show ?thesis using v d r by blast
qed
lemma backend_safe:
 "poolOk C Z Q \<Longrightarrow> backend C Z Q \<noteq> TypeError"
 unfolding poolOk_def
 by (drule spec[where x="[]"]) (auto simp:backend_def verify_all split:option.splits)
theorem reachable_backend_safe:
 "(move C)\<^sup>*\<^sup>* (initial P X a) (St Z Q gs) \<Longrightarrow> typecheck C P X a \<Longrightarrow> backend C Z Q \<noteq> TypeError"
 by (drule reachable_safe,assumption,auto dest:backend_safe)
theorem vm_safe:
 assumes check:"typecheck C P X g"
 shows "(\<lambda>v w. w\<in>set (tick C v))\<^sup>*\<^sup>* (enc (initial P X g)) v \<Longrightarrow>
    \<exists>s. v=enc s \<and> invariant C s"
proof (induction rule:rtranclp_induct)
 case base then show ?case using check by (auto simp:typecheck_iff intro:initial_ok)
next
 case (step a b)
 obtain s where s:"a=enc s" "invariant C s" using step.IH by blast
 obtain t where t:"b=enc t" "t\<in>set(step C s)" using step.hyps(2) by (auto simp:s lockstep)
 show ?case using step_preservation[OF step_sound[OF t(2)] s(2)] t by blast
qed
lemma constrain_code[code]:
 "constrain C Z Q L T a b=(let f=frozen C Z Q in
   (L,T,propagate (length Z) (world C Z) f a,propagate (length Z) (world C Z) f b)#Q)"
 by (simp add:constrain_def Let_def)
lemma naive_code [code]:
 "naive n C (St Z Q gs)=(if n=0 then [] else if gs=[] then finish C Z Q
    else concat (map (naive (n-1) C) (step C (St Z Q gs))))"
 by (cases n) auto
lemma drive_code [code]:
 "drive C [] acc=rev acc"
 "drive C ((n,St Z Q gs)#cs) acc=
  (if n=0 then drive C cs acc else if gs=[] then drive C cs (rev (finish C Z Q)@acc)
    else drive C (map (Pair (n-1)) (tick C (St Z Q gs)) @ cs) acc)"
 by (cases n;cases gs;simp)+
lemma lookup_code [code]:
 "lookup [] i=None"
 "lookup (x#xs) i=(if i=0 then Some x else lookup xs (i-1))"
 by (cases i; simp)+
lemma path_code [code]:
 "path n=(if n=0 then [] else odd (n-1)#path ((n-1) div 2))"
 by (cases n) simp_all
lemma raise_code [code]:
 "raiseOver n k t=(if k=0 then t else Apply (raiseOver n (k-1) t) (Bound (n-k)))"
 by (cases k) simp_all
ML \<open>
  val checked = @{thms preservation_star strong_normalization nf_unique conversion_iff
    long_unique canonNF_ok normalize_correct longForm_correct instance_preservation
    typed_mgu typed_principal end_to_end failure_exact typed_sound_mgu typed_complete
    executable_refinement runTyped_principal runTyped_complete functional_argument
    infer_iff checked_term goal_iff typecheck_iff pattern_guard backend_ok backend_complete
    consistent forced_iff frozen_code propagation_exact propagated_type render_type
    step_preservation reachable_safe reachable_backend_safe vm_safe step_sound step_complete
    interpreter_sound interpreter_complete emits lockstep drive_code stack_correct identical
    wam_sound wam_complete end_to_end_iff end_to_end_factor visible_typed visible_factor
    pattern_error_sound pattern_error_exact diagnostic_lockstep scan_conservative identical_reports answers_preserved
    reported_sound reported_exact}
  val _ = if null (Thm_Deps.all_oracles checked)
    then writeln ("Verified " ^ string_of_int (length checked) ^ " results without oracle dependencies")
    else error "Unexpected oracle dependency"
\<close>
export_code reportNaive reportWam diagnose visible executeNaive executeWam typecheck backend normalize meta integer_of_nat nat_of_integer
 in Scala module_name LP file_prefix "LP"
end
