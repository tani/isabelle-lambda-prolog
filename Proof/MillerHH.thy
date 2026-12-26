theory MillerHH imports HOHH begin

section \<open>A local sufficient condition on raised terms\<close>

text \<open>Check one term in isolation, including all partial replacements
by closed rigid normal forms of the right type. No history of unification,
solvability test or choice of final witness signature occurs in this test.\<close>
definition imagesM where
 "imagesM C Z f = (ALL i t. f i=Some t -->
    rigid 0 t & (ALL u. ~ BE t u) & typesOf (world C Z) [] [] (quoteD (world C Z) 0 (world C Z i) t) (world C Z i))"
definition stableM where
 "stableM C Z L T a = (ALL f Y. imagesM C Z f -->
    accepts C (doms (Z@Y)) (results (Z@Y)) L T
      (eraseT (length L) (propagate (length Z) (world C Z) f a)))"

lemma frozenM: "imagesM C Z (frozen C Z Q)"
proof (unfold imagesM_def, intro allI impI)
 fix i t assume a:"frozen C Z Q i=Some t"
 have r:"rigid 0 t" using frozen_ok[OF a] unfolding forced_def by blast
 obtain H s where b:"solves C Z Q H s" using frozen_ok[OF a]
   unfolding forced_def viable_def solvable_def by blast
 have c:"nf (s i)=t" using frozen_ok[OF a] b unfolding forced_def by blast
 have n:"ALL u. ~ BE t u" using nf_correct[OF sol_type[OF b,of i]] c unfolding nf_rel_def by simp
 have ty:"typesOf (world C Z) [] [] (quoteD (world C Z) 0 (world C Z i) t) (world C Z i)"
   by (rule image_typed[OF a])
 show "rigid 0 t & (ALL u. ~ BE t u) & typesOf (world C Z) [] [] (quoteD (world C Z) 0 (world C Z i) t) (world C Z i)"
   using r n ty by blast
qed

definition localM :: "env => sub => checkHH" where
 "localM C s Z Q L T a b U = (plain s Z Q L T a b U &
   stableM C Z L T a & stableM C Z L T b)"
definition poolM where
 "poolM C Z Q = (poolOk C Z Q & (ALL Y. list_all (patterned C (Z@Y)) (map eraseEq Q)))"
lemma extendM: "poolM C Z Q ==> poolM C (extend Z L X) Q"
 unfolding poolM_def using pool_ext[of C Z Q L X] by (simp add:extend_def; blast)
lemma finalM: "poolM C Z Q ==> fragment C Z Q"
 unfolding poolM_def poolOk_def by (metis append_Nil2 pattern_guard)
lemma stepM:
 assumes p:"poolM C Z Q" and k:"EX Y. V=Z@Y"
 and r:"localM C s Z I L T (atL L e a) (atL L f b) J"
 and x:"scoped C Z L e E" and y:"scoped C Z L f B"
 and t:"typesOf (rigidEnv C) E [] a T" and u:"typesOf (rigidEnv C) B [] b T"
 shows "EX U. guarded C V s Z Q L T (atL L e a) (atL L f b) U & poolM C Z U"
proof -
 let ?U="constrain C Z Q L T (atL L e a) (atL L f b)"
 have q:"poolOk C Z Q" using p by (simp add:poolM_def)
 have ok:"poolOk C Z ?U" by (rule pool_add[OF q x y t u])
 have m:"poolM C Z ?U" using ok p r frozenM[of C Z Q]
   unfolding localM_def poolM_def stableM_def constrain_def by (simp add:Let_def; blast)
 show ?thesis using m finalM[OF m] raw_pool[OF q x y t u] ok k r
  unfolding guarded_def localM_def plain_def by blast
qed
lemma growsM: "hh R d L e g Z I W J ==> EX Y. W=Z@Y"
 by (induction rule:hh.induct) (metis extend_def append_Nil2 append_assoc)+
lemma transM: "EX Y. M=Z@Y ==> EX Y. V=M@Y ==> EX Y. V=Z@Y"
 by (metis append_assoc)


theorem decorateM:
 assumes tree:"hh (localM C s) d L e g Z I W J"
 and v:"EX Y. V=W@Y" and q:"poolM C Z Q" and db:"dbOk C Z L d"
 and sc:"scoped C Z L e E" and t:"validG (rigidEnv C) E g"
 shows "EX S. hh (guarded C V s) d L e g Z Q W S & poolM C W S"
 using tree v q db sc t
proof (induction arbitrary:Q E rule:hh.induct)
 case (equal Z I L T e a b J d)
 have t:"typesOf (rigidEnv C) E [] a T" "typesOf (rigidEnv C) E [] b T"
   using equal.prems(5) by (simp_all add:shapes)
 show ?case using stepM[OF equal.prems(2,1) equal.hyps equal.prems(4,4) t] by (blast intro:hh.equal)
next
 case (both d L e a Z I M U b W J)
 have t:"validG (rigidEnv C) E a" "validG (rigidEnv C) E b"
   using both.prems(5) by (simp_all add:shapes)
 obtain S where l:"hh (guarded C V s) d L e a Z Q M S" and q:"poolM C M S"
  using both.IH(1)[OF transM[OF growsM[OF both.hyps(2)] both.prems(1)] both.prems(2-4) t(1)] by blast
 obtain Y where m:"M=Z@Y" using growsM[OF both.hyps(1)] by blast
 have db:"dbOk C M L d" using db_ext[OF both.prems(3),of "[]" Y] by (simp add:extend_def m)
 have sc:"scoped C M L e E" using scope_ext[OF both.prems(4),of "[]" Y] by (simp add:extend_def m)
 show ?case using both.IH(2)[OF both.prems(1) q db sc t(2)] l by (blast intro:hh.both)
next
 case (backchain g p a X h b z d Z L I e U W J)
 obtain B where f:"scoped C Z L z B" and ht:"typesOf (rigidEnv C) (X@B) [] h propT"
   and bt:"validG (rigidEnv C) (X@B) b"
   using backchain.prems(3) backchain.hyps(2) unfolding dbOk_def by blast
 have k:"EX Y. V=extend Z L X@Y" by (rule transM[OF growsM[OF backchain.hyps(4)] backchain.prems(1)])
 obtain S where r:"guarded C V s (extend Z L X) Q L propT (atL L e a) (atL L (alloc Z L X z) h) S"
   and q:"poolM C (extend Z L X) S"
   using stepM[OF extendM[OF backchain.prems(2)] k backchain.hyps(3) scope_ext[OF backchain.prems(4)]
       scope_alloc[OF f] target_type[OF backchain.hyps(1) backchain.prems(5)] ht] by blast
 show ?case using backchain.IH[OF backchain.prems(1) q db_ext[OF backchain.prems(3)] scope_alloc[OF f] bt]
   by (blast intro:hh.backchain[where R="guarded C V s", OF backchain.hyps(1,2) r])
next
 case first show ?case using first.IH[OF first.prems(1-4)] first.prems(5)
   by (simp only:shapes; blast intro:hh.first)
next
 case second show ?case using second.IH[OF second.prems(1-4)] second.prems(5)
   by (simp only:shapes; blast intro:hh.second)
next
 case generic show ?case using generic.IH[OF generic.prems(1,2) db_pi[OF generic.prems(3)] scope_pi[OF generic.prems(4)]]
   generic.prems(5) by (simp only:shapes; blast intro:hh.generic)
next
 case witness show ?case using witness.IH[OF witness.prems(1) extendM[OF witness.prems(2)] db_ext[OF witness.prems(3)] scope_alloc[OF witness.prems(4)]]
   witness.prems(5) by (simp only:shapes append.simps; blast intro:hh.witness)
next
 case imply show ?case using imply.IH[OF imply.prems(1,2) _ imply.prems(4)] imply.prems(5)
   local_db[OF imply.prems(3,4)] by (simp only:shapes; blast intro:hh.imply)
qed (blast intro:hh.truth)


definition uniformM where
 "uniformM C P X g V H s = (wellTyped C P X g & witnesses C V H s &
   hh (localM C s) (map closeRule P) [] (alloc [] [] X []) g X [] V [])"
lemma ordinaryM: assumes a:"uniformM C P X g V H s" shows " uniform C P X g V H s"
proof -
 have "hh (localM C s) d L e a Z I W J ==> hh (plain s) d L e a Z I W J" for d L e a Z I W J
   by (induction rule:hh.induct) (auto simp:localM_def intro:hh.intros)
 then show ?thesis using a unfolding uniformM_def uniform_def by blast
qed

theorem completeM:
 assumes a:"uniformM C P X g V H s"
 shows "EX S K m k d. substitution meta K (results V) H d &
  (ALL i<length X. s (meta i) \<simeq> parS 0 d (visible X m ! i)) &
  (ALL n>=k. (V,S,K,m):set (executeNaive n C P X g) & (V,S,K,m):set (executeWam n C P X g))"
proof -
 have t:"wellTyped C P X g" and w:"witnesses C V H s"
  and h:"hh (localM C s) (map closeRule P) [] (alloc [] [] X []) g X [] V []"
   using a unfolding uniformM_def by auto
 have sc:"scoped C X [] (alloc [] [] X []) X"
   using scope_alloc[OF scope_empty,where C=C and Z="[]" and L="[]" and X=X] by (simp add:extend_def)
 have u:"validG (rigidEnv C) X g" using t by (simp add:wellTyped_def)
 have q:"poolM C X []" by (simp add:poolM_def poolOk_def)
 have v:"EX Y. V=V@Y" by (metis append_Nil2)
 obtain S where ad:"admissibleHH C P X g V H s S" and m:"poolM C V S"
   using decorateM[OF h v q initial_db[OF t] sc u] w t unfolding admissibleHH_def by blast
 show ?thesis by (rule exI[of _ S],rule computed_answer[OF ad finalM[OF m]])
qed

section \<open>Structural conditions independent of proof search\<close>

text \<open>A conjunction may allocate arbitrarily many fresh witnesses on
the left. A local rule can be used under further eigenparameters B as
well as further witnesses Y. Applications are checked after raising.\<close>
fun safeG :: "env => types => types => frameEnv => goal => bool" where
 "safeG C Z L e Done=True"
| "safeG C Z L e (Eq T a b)=(stableM C Z L T (atL L e a) & stableM C Z L T (atL L e b))"
| "safeG C Z L e (Call p a)=(ALL Y. stableM C (Z@Y) L propT (atL L e a))"
| "safeG C Z L e (Dyn a)=(ALL Y. stableM C (Z@Y) L propT (atL L e a))"
| "safeG C Z L e (Both a b)=(safeG C Z L e a & (ALL Y. safeG C (Z@Y) L e b))"
| "safeG C Z L e (Either a b)=(safeG C Z L e a & safeG C Z L e b)"
| "safeG C Z L e (AllG A a)=safeG C Z (A#L) (Eigen (length L)#e) a"
| "safeG C Z L e (ExG A a)=safeG C (extend Z L [A]) L (alloc Z L [A] e) a"
| "safeG C Z L e (Local p X h b a)=(safeG C Z L e a &
   (ALL Y B. let W=extend (Z@Y) (B@L) X; z=alloc (Z@Y) (B@L) X e in
     stableM C W (B@L) propT (atL (B@L) z h) & safeG C W (B@L) z b))"

definition safeD where
 "safeD C Z L d = (ALL p X h b e. Cl p X h b e:set d -->
   (ALL Y B. let W=extend (Z@Y) (B@L) X; z=alloc (Z@Y) (B@L) X e in
     stableM C W (B@L) propT (atL (B@L) z h) & safeG C W (B@L) z b))"
lemma weakenD: "safeD C Z L d ==> safeD C (Z@Y) (B@L) d"
 unfolding safeD_def
 apply (intro allI impI)
 subgoal for p X h b e A D
   by (drule spec[where x=p],drule spec[where x=X],drule spec[where x=h],
       drule spec[where x=b],drule spec[where x=e],drule mp,assumption,
       drule spec[where x="Y@A"],drule spec[where x="D@B"],simp add:append_assoc Let_def)
 done
lemma futureD: "safeD C Z L d ==> safeD C (extend Z M X) L d"
 using weakenD[where B="[]" and Y="map (telescope M) X"] by (simp add:extend_def)
lemma useD:
 assumes d:"safeD C Z L d" and r:"Cl p X h b e:set d"
 shows "stableM C (extend Z L X) L propT (atL L (alloc Z L X e) h) &
        safeG C (extend Z L X) L (alloc Z L X e) b"
 using d[unfolded safeD_def,rule_format,OF r,of "[]" "[]"] by (simp add:Let_def)
lemma useG: "target g p a ==> safeG C Z L e g ==> stableM C (extend Z L X) L propT (atL L e a)"
 by (cases g; auto simp:extend_def)

lemma annotateM:
 assumes h:"hh (plain s) d L e g Z I W J" and d:"safeD C Z L d" and a:"safeG C Z L e g"
 shows "hh (localM C s) d L e g Z I W J"
 using h d a
proof (induction rule:hh.induct)
 case (both d L e a Z I M U b W J)
 obtain Y where y:"M=Z@Y" using growsM[OF both.hyps(1)] by blast
 have m:"safeD C M L d" using weakenD[OF both.prems(1),of Y "[]"] by (simp add:y)
 show ?case using both.IH(1)[OF both.prems(1)] both.IH(2)[OF m] both.prems(2)
   by (simp only:safeG.simps y; blast intro:hh.both)
next
 case (generic d A L e a Z I W J)
 have m:"safeD C Z (A#L) d" using weakenD[OF generic.prems(1),of "[]" "[A]"] by simp
 show ?case using generic.IH[OF m] generic.prems(2) by (simp only:safeG.simps; blast intro:hh.generic)
next
 case (imply p X h b e d L a Z I W J)
 have m:"safeD C Z L (Cl p X h b e#d)" using imply.prems by (auto simp:safeD_def)
 show ?case using imply.IH[OF m] imply.prems(2) by (simp only:safeG.simps; blast intro:hh.imply)
next
 case (backchain g p a X h b z d Z L I e U W J)
 note r=useD[OF backchain.prems(1) backchain.hyps(2)]
 show ?case
   apply (rule hh.backchain[where U=U, OF backchain.hyps(1,2)])
    apply (simp add:localM_def backchain.hyps(3) useG[OF backchain.hyps(1) backchain.prems(2)] conjunct1[OF r])
   by (rule backchain.IH[OF futureD[OF backchain.prems(1)] conjunct2[OF r]])
qed (auto simp:localM_def intro:hh.truth hh.equal hh.first hh.second hh.witness futureD)

definition safeM where
 "safeM C P X g = (safeD C X [] (map closeRule P) & safeG C X [] (alloc [] [] X []) g)"
theorem safe_uniform:
 "safeM C P X g ==> uniform C P X g V H s = uniformM C P X g V H s"
 using ordinaryM[of C P X g V H s] unfolding safeM_def uniformM_def uniform_def
 by (blast intro:annotateM)
theorem safe_machine:
 assumes a:"safeM C P X g"
 shows "(EX V H s. uniform C P X g V H s) = (EX n. executeWam n C P X g ~= [])"
proof
 assume "EX V H s. uniform C P X g V H s"
 then obtain V H s where u:"uniformM C P X g V H s" using safe_uniform[OF a] by blast
 obtain S K m k where "(V,S,K,m):set (executeWam k C P X g)"
   using completeM[OF u] by (metis order_refl)
 then show "EX n. executeWam n C P X g ~= []" by (metis empty_iff list.set(1))
next
 assume "EX n. executeWam n C P X g ~= []"
 then obtain n where "executeWam n C P X g ~= []" by blast
 then obtain x xs where "executeWam n C P X g=x#xs" by (cases "executeWam n C P X g") auto
 then obtain V S K m where "(V,S,K,m):set (executeWam n C P X g)" by (cases x; auto)
 then show "EX V H s. uniform C P X g V H s" by (blast intro:machine_uniform)
qed
end
