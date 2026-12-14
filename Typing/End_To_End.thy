theory End_To_End imports Output begin

text \<open>Ordinary pointwise factorization of simultaneous substitutions.
  The target signature may change the types of slots reserved for unknowns.
  All rigid symbols retain their types.\<close>
definition rawMGU where
 "rawMGU j C E R S K m \<longleftrightarrow> rawSol j E R (sig j C K R) S m \<and>
  (\<forall>H s. agrees j C H \<longrightarrow> rawSol j E R H S s \<longrightarrow>
    (\<exists>d. substitution j K R H d \<and> (\<forall>i. s i \<simeq> parS 0 d (m i))))"
definition solvable where
 "solvable j C E R S \<longleftrightarrow> (\<exists>H s. agrees j C H \<and> rawSol j E R H S s)"
lemma target_agrees: "agrees j C (sig j C K R)" by (simp add:agrees_def sig_def)
lemma self_agrees: "agrees j C C" by (simp add:agrees_def)

theorem end_to_end:
 assumes p:"presentation j C E R S Q" and ok:"miller (arity E) (internal (erase Q))=Yes s M"
 shows "rawMGU j C E R S (residual E M) (theta j E (residual E M) (mgu (arity E) s M))"
proof -
 let ?u="mgu (arity E) s M"
 let ?K="residual E M"
 let ?H="sig j C ?K R"
 have i:"inj j" using p unfolding presentation_def by blast
 have g:"\<And>H. agrees j C H \<Longrightarrow> principalD H E R Q ?K ?u"
   by (rule typed_principal[OF presented_input[OF p] ok],assumption)
 have sa:"\<And>x. safeO j (?u x)"
   by (rule safe_output[OF p canonical_mgu[OF ok erase_patterns[OF presented_input[OF p self_agrees]]]])
 show ?thesis unfolding rawMGU_def
 proof (intro conjI allI impI)
  have idt:"typedSub ?H ?K R (openSub j ?K Var)" by (rule openSub_type[OF ident[OF i]])
  show "rawSol j E R ?H S (theta j E ?K ?u)" unfolding theta_def
    by (rule raw_close[OF p]) (use g[where H="?H",OF target_agrees] idt in \<open>unfold principalD_def,blast\<close>)
 next
  fix H v assume a:"agrees j C H" and v:"rawSol j E R H S v"
  have t:"substitution j E R H v" using v unfolding rawSol_def by blast
  have ou:"out H E R ?K ?u" using g[OF a] unfolding principalD_def by blast
  obtain d where d:"typedSub H ?K R d" "\<And>x. openSub j E v x \<simeq> plugD E ?u d x"
   using g[OF a] raw_open[OF p v] unfolding principalD_def by blast
  show "\<exists>r. substitution j ?K R H r \<and> (\<forall>k. v k \<simeq> parS 0 r (theta j E ?K ?u k))"
  proof (intro exI[of _ "closeSub j ?K d"] conjI allI)
   show "substitution j ?K R H (closeSub j ?K d)" by (rule closeSub_type[OF i d(1)])
   fix k
   show "v k \<simeq> parS 0 (closeSub j ?K d) (theta j E ?K ?u k)"
    by (rule cv_trans[OF reopen[OF i t]],rule cv_trans[OF closeSub_cv[OF i d(2)]],
        rule cv_sym[OF theta_apply[OF i ou sa]])
  qed
 qed
qed

theorem unifyC_raw:
 assumes p:"presentation j C E R S Q" and ok:"unifyC (arity E) (erase Q)=Some u"
 shows "\<exists>K. rawMGU j C E R S K (theta j E K u)"
 using ok by (auto simp:unifyC_def split:answer.splits intro:end_to_end[OF p])
theorem failure_exact:
 assumes p:"presentation j C E R S Q"
 shows "unifyC (arity E) (erase Q)=None \<longleftrightarrow> \<not>solvable j C E R S"
proof
 assume n:"unifyC (arity E) (erase Q)=None"
 show "\<not>solvable j C E R S"
 proof
  assume "solvable j C E R S"
  then obtain H v where h:"agrees j C H" "rawSol j E R H S v" unfolding solvable_def by blast
  show False using unifyC_complete[OF presented_input[OF p h(1)] raw_open[OF p h(2)]] n by simp
 qed
next
 assume "\<not>solvable j C E R S"
 then show "unifyC (arity E) (erase Q)=None"
   using unifyC_raw[OF p] unfolding solvable_def rawMGU_def
   by (cases "unifyC (arity E) (erase Q)") (blast intro:target_agrees)+
qed
end
