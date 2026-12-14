theory Preservation imports Operational begin
lemma quote_typing:
 assumes h:"agrees meta C H"
 shows "ctx B H \<turnstile> t : T \<Longrightarrow> rigid (length B) t \<Longrightarrow> (\<forall>u. \<not>BE t u) \<Longrightarrow>
  typesOf (world C W) [] (B@L) (quoteD (ctx B (world C Z)) (length B) T t) T \<and>
  ((\<forall>s. t\<noteq>D s) \<longrightarrow> headT (ctx B (world C Z)) t=T)"
proof (induction t arbitrary:B T)
 case (Var i)
 show ?case
 proof (cases "i<length B")
  case True then show ?thesis using Var.prems by (auto simp:infer_iff[symmetric] lookup_iff nth_append ctx_def)
 next
  case False
  have a:"meta (indexD (i-length B))\<noteq>i-length B" using False Var.prems by simp
  have b:"i-length B\<notin>range meta" using a by auto
  have c:"H (i-length B)=C (i-length B)" using h b unfolding agrees_def by blast
  show ?thesis using Var.prems False by (auto simp:infer_iff[symmetric] ctx_def world_def pick_def a c)
 qed
next
 case (Abs t)
 obtain A R where a:"T=Arr A R" "ctx (A#B) H \<turnstile> t : R" using Abs.prems by (auto simp:ctx_cons)
 have b:"rigid (length (A#B)) t" "\<forall>u. \<not>BE t u" using Abs.prems by (simp,blast)
 show ?case using Abs.IH[OF a(2) b] by (auto simp:a ctx_cons intro:typesOf.lam)
next
 case (App f x)
 obtain A where a:"ctx B H \<turnstile> f : Arr A T" "ctx B H \<turnstile> x : A" using App.prems by auto
 have n:"\<forall>s. f\<noteq>D s" using App.prems by force
 have b:"rigid (length B) f" "rigid (length B) x" "\<forall>u. \<not>BE f u" "\<forall>u. \<not>BE x u"
   using App.prems by (simp,simp,blast,blast)
 note l=App.IH(1)[OF a(1) b(1) b(3)]
 note r=App.IH(2)[OF a(2) b(2) b(4)]
 have e:"headT (ctx B (world C Z)) f=Arr A T" using l n by blast
 show ?case using l r by (auto simp:e intro:typesOf.app)
qed
lemma image_typed:
 assumes a:"frozen C Z Q i=Some t"
 shows "typesOf (world C W) [] L (quoteD (world C Z) 0 (world C Z i) t) (world C Z i)"
proof -
 obtain H s where b:"solves C Z Q H s" using frozen_ok[OF a]
   unfolding forced_def viable_def solvable_def by blast
 have c:"rigid 0 t" "nf (s i)=t" using frozen_ok[OF a] b unfolding forced_def by blast+
 have v:"ctx [] H \<turnstile> t : world C Z i" using nf_typed[OF sol_type[OF b,of i]] c by simp
 have f:"\<forall>u. \<not>BE t u" using nf_correct[OF sol_type[OF b,of i]] c unfolding nf_rel_def by simp
 show ?thesis using quote_typing[OF conjunct1[OF b] v _ f,where W=W and Z=Z and L=L] c by simp
qed
lemma propagated_type:
 "typesOf (world C (Z@Y)) [] L a T \<Longrightarrow>
  typesOf (world C (Z@Y)) [] L (propagate (length Z) (world C Z) (frozen C Z Q) a) T"
proof (induction rule:typesOf.induct)
 case (symbol L i)
 have eq:"indexD i<length Z \<Longrightarrow> world C (Z@Y) i=world C Z i"
  by (simp add:world_def pick_def entry_def nth_append)
 show ?case
 proof (cases "meta (indexD i)=i \<and> indexD i<length Z")
  case True
  show ?thesis using eq[OF conjunct2[OF True]] True
    by (cases "frozen C Z Q i") (auto simp:infer_iff[symmetric] dest:image_typed[unfolded infer_iff[symmetric]])
 next
  case False then show ?thesis by (simp add:typesOf.symbol)
 qed
qed (auto intro:typesOf.intros)

definition poolOk where
 "poolOk C Z Q \<longleftrightarrow> (\<forall>Y. list_all (correctEq (world C (Z@Y))) Q)"
definition dbOk where
 "dbOk C Z L d \<longleftrightarrow> (\<forall>p X h b z. Cl p X h b z\<in>set d \<longrightarrow>
   (\<exists>E. scoped C Z L z E \<and> lead h=Some p \<and> typesOf (rigidEnv C) (X@E) [] h propT \<and> validG (rigidEnv C) (X@E) b))"
fun frameOk where
 "frameOk C Z (F d L e a)=(dbOk C Z L d \<and> (\<exists>E. scoped C Z L e E \<and> validG (rigidEnv C) E a))"
fun invariant where
 "invariant C (St Z Q gs)=(poolOk C Z Q \<and> list_all (frameOk C Z) gs)"
lemma pool_ext: "poolOk C Z Q \<Longrightarrow> poolOk C (extend Z L X) Q"
 unfolding poolOk_def extend_def by (simp;blast)
lemma db_ext: "dbOk C Z L d \<Longrightarrow> dbOk C (extend Z V X) L d"
 unfolding dbOk_def extend_def by (meson scope_weak[where B="[]",simplified])
lemma db_pi: "dbOk C Z L d \<Longrightarrow> dbOk C Z (A#L) d"
 unfolding dbOk_def by (meson scope_weak[where Y="[]" and B="[A]",simplified])
lemma scope_ext: "scoped C Z L e E \<Longrightarrow> scoped C (extend Z V X) L e E"
 unfolding extend_def by (rule scope_weak[where B="[]",simplified])
lemma frames_ext:
 "list_all (frameOk C Z) gs \<Longrightarrow> list_all (frameOk C (extend Z L X)) gs"
proof -
 have a:"\<And>g. frameOk C Z g \<Longrightarrow> frameOk C (extend Z L X) g"
  apply (rename_tac g,case_tac g,simp)
  by (meson db_ext scope_ext)
 assume h:"list_all (frameOk C Z) gs"
 show ?thesis using a h by (auto simp:list_all_iff)
qed
lemma pool_add:
 "poolOk C Z Q \<Longrightarrow> scoped C Z L e E \<Longrightarrow> scoped C Z L f V \<Longrightarrow>
  typesOf (rigidEnv C) E [] a T \<Longrightarrow> typesOf (rigidEnv C) V [] b T \<Longrightarrow>
  poolOk C Z (constrain C Z Q L T (atL L e a) (atL L f b))"
 unfolding poolOk_def constrain_def by (auto simp:Let_def intro:propagated_type render_type[where B="[]",simplified])
lemma initial_db: "wellTyped C P X a \<Longrightarrow> dbOk C Z L (map closeRule P)"
proof -
 assume w:"wellTyped C P X a"
 show ?thesis unfolding dbOk_def
 proof (intro allI impI)
  fix p E h b z assume "Cl p E h b z\<in>set (map closeRule P)"
  then obtain c where u:"c\<in>set P" "Cl p E h b z=closeRule c" by auto
  have t:"Rule p E h b\<in>set P \<and> z=[]" by (cases c) (use u in auto)
  show "\<exists>V. scoped C Z L z V \<and> lead h=Some p \<and> typesOf (rigidEnv C) (E@V) [] h propT \<and> validG (rigidEnv C) (E@V) b"
    by (rule exI[of _ "[]"]) (use w t in \<open>auto simp:wellTyped_def\<close>)
 qed
qed
lemma initial_ok:
 "wellTyped C P X a \<Longrightarrow> invariant C (initial P X a)"
proof -
 assume h:"wellTyped C P X a"
 have s:"scoped C X [] (alloc [] [] X []) X" using scope_alloc[OF scope_empty,where C=C and Z="[]" and L="[]" and X=X]
   by (simp add:extend_def)
 show ?thesis using s initial_db[OF h,of X "[]"] h by (auto simp:wellTyped_def initial_def poolOk_def)
qed
lemma target_type:
 "target g p a \<Longrightarrow> validG G E g \<Longrightarrow> typesOf G E [] a propT"
 by (cases g) (auto simp:goal_iff[symmetric] infer_iff)
lemma local_db:
 "dbOk C Z L d \<Longrightarrow> scoped C Z L e E \<Longrightarrow> lead h=Some p \<Longrightarrow> typesOf (rigidEnv C) (X@E) [] h propT \<Longrightarrow>
   validG (rigidEnv C) (X@E) b \<Longrightarrow> dbOk C Z L (Cl p X h b e#d)"
 by (auto simp:dbOk_def; blast)
lemma shapes:
 "validG G E (Eq T a b)=(typesOf G E [] a T \<and> typesOf G E [] b T)"
 "validG G E (Both g u)=(validG G E g \<and> validG G E u)"
 "validG G E (Either g u)=(validG G E g \<and> validG G E u)"
 "validG G E (AllG A g)=validG G (A#E) g"
 "validG G E (ExG A g)=validG G (A#E) g"
 "validG G E (Local p X h u g)=(lead h=Some p \<and> typesOf G (X@E) [] h propT \<and> validG G (X@E) u \<and> validG G E g)"
 by (simp_all add:goal_iff[symmetric] infer_iff)
theorem step_preservation:
 "move C s v \<Longrightarrow> invariant C s \<Longrightarrow> invariant C v"
proof (induction rule:move.induct)
 case (resolve g p a X h b z d Z L Q e gs)
 obtain E where s:"scoped C Z L e E" and u:"validG (rigidEnv C) E g"
   and q:"poolOk C Z Q" and db:"dbOk C Z L d" and gs:"list_all (frameOk C Z) gs"
   using resolve.prems by auto
 obtain V where t:"scoped C Z L z V" and r:"typesOf (rigidEnv C) (X@V) [] h propT"
   and j:"validG (rigidEnv C) (X@V) b"
   using db resolve.hyps(2) unfolding dbOk_def by blast
 have pool: "poolOk C (extend Z L X) (constrain C (extend Z L X) Q L propT (atL L e a) (atL L (alloc Z L X z) h))"
   by (rule pool_add[OF pool_ext[OF q] scope_ext[OF s] scope_alloc[OF t] target_type[OF resolve.hyps(1) u] r])
 show ?case using pool db_ext[OF db,of L X] frames_ext[OF gs,of L X] scope_alloc[OF t,of X] j by auto
qed (auto simp:shapes intro:pool_add db_pi db_ext frames_ext pool_ext local_db scope_pi scope_alloc[where X="[A]" for A,simplified])
theorem reachable_safe:
 "(move C)\<^sup>*\<^sup>* (initial P X a) v \<Longrightarrow> typecheck C P X a \<Longrightarrow> invariant C v"
 by (induction rule:rtranclp_induct) (auto simp:typecheck_iff intro:initial_ok step_preservation)
end
