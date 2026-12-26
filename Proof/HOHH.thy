theory HOHH imports "LP_Search.Unified" begin

section \<open>Uniform proofs and valuations\<close>

text \<open>Uniform proofs for the monomorphic clause and goal syntax of this
development. Z names the witnesses already chosen. A fixed simultaneous
valuation supplies existential witnesses and clause instances, raised
over exactly the eigenvariables in scope. Q is an auxiliary annotation:
in the ordinary judgment it is constant and has no logical force.\<close>

type_synonym checkHH = "types => pool => types => ty => expr => expr => pool => bool"
inductive hh :: "checkHH => closure list => types => frameEnv => goal => types => pool => types => pool => bool" for R where
 truth: "hh R d L e Done Z Q Z Q"
| equal: "R Z Q L T (atL L e a) (atL L e b) U ==> hh R d L e (Eq T a b) Z Q Z U"
| both: "hh R d L e a Z Q W U ==> hh R d L e b W U V S ==> hh R d L e (Both a b) Z Q V S"
| first: "hh R d L e a Z Q V S ==> hh R d L e (Either a b) Z Q V S"
| second: "hh R d L e b Z Q V S ==> hh R d L e (Either a b) Z Q V S"
| generic: "hh R d (A#L) (Eigen (length L)#e) a Z Q V S ==> hh R d L e (AllG A a) Z Q V S"
| witness: "hh R d L (alloc Z L [A] e) a (extend Z L [A]) Q V S ==> hh R d L e (ExG A a) Z Q V S"
| imply: "hh R (Cl p X h b e#d) L e a Z Q V S ==> hh R d L e (Local p X h b a) Z Q V S"
| backchain: "target g p a ==> Cl p X h b z : set d ==>
 R (extend Z L X) Q L propT (atL L e a) (atL L (alloc Z L X z) h) U ==>
 hh R d L (alloc Z L X z) b (extend Z L X) U V S ==> hh R d L e g Z Q V S"

definition matchesHH where
 "matchesHH s L a b = (parS (length L) s (eraseT (length L) a) \<simeq> parS (length L) s (eraseT (length L) b))"
definition plain :: "sub => checkHH" where
 "plain s Z Q L T a b U = (matchesHH s L a b & U=Q)"
definition witnesses where
 "witnesses C V H s = (agrees meta C H & substitution meta (doms V) (results V) H s)"
definition uniform where
 "uniform C P X g V H s = (wellTyped C P X g & witnesses C V H s &
 hh (plain s) (map closeRule P) [] (alloc [] [] X []) g X [] V [])"

definition satisfies :: "sub => pool => bool" where
 "satisfies s Q = (ALL q:set Q. case q of (L,T,a,b) => matchesHH s L a b)"
lemma sat_cons[simp]: "satisfies s ((L,T,a,b)#Q) = (matchesHH s L a b & satisfies s Q)"
 by (simp add:satisfies_def)
lemma sat_nil[simp]: "satisfies s []" by (simp add:satisfies_def)
lemma raw_sat:
 "rawSol meta (doms Z) (results Z) H (map eraseEq Q) s =
 (substitution meta (doms Z) (results Z) H s & satisfies s Q)"
 by (induction Q) (auto simp:rawSol_def matchesHH_def satisfies_def split:prod.splits)

section \<open>Stability under signature extension\<close>

text \<open>Changing types of future witnesses cannot affect earlier equations.
The argument uses syntax-directed typing under two signatures.\<close>
lemma stable_term:
 assumes alt: "!!i. domains (G i)=domains (J i)"
 and eq: "!!i. G i=J i ==> s i=w i"
 and t: "typesOf G [] L a T" and u: "typesOf J [] L a U"
 shows "domains T=domains U & (T=U --> parS (length L) s (eraseT (length L) a) = parS (length L) w (eraseT (length L) a))"
 using t u
proof (induction a arbitrary:L T U)
 case (Apply f x)
 obtain A B where h:"typesOf G [] L f (Arr A T)" "typesOf J [] L f (Arr B U)"
  "typesOf G [] L x A" "typesOf J [] L x B"
  using Apply.prems by (auto simp:infer_iff[symmetric] applyTy_iff)
 show ?case using Apply.IH(1)[OF h(1,2)] Apply.IH(2)[OF h(3,4)] by auto
next
 case (Bind A x)
 obtain B D where h:"T=Arr A B" "U=Arr A D" "typesOf G [] (A#L) x B" "typesOf J [] (A#L) x D"
  using Bind.prems by (auto simp:infer_iff[symmetric] split:option.splits)
 show ?case using Bind.IH[OF h(3,4)] by (auto simp:h)
qed (auto simp:infer_iff[symmetric] alt eq lookup_iff split:option.splits)

definition truncateHH :: "types => types => sub => sub" where
 "truncateHH Z V s i=(if meta (indexD i)=i & length Z <= indexD i & indexD i < length V then s (meta (length V)) else s i)"
lemma restrictHH:
 assumes wit:"witnesses C (Z@Y) H s" and ok:"poolOk C Z Q"
 shows "solves C Z Q H (truncateHH Z (Z@Y) s) = satisfies s Q"
proof -
 let ?w="truncateHH Z (Z@Y) s"
 have h:"agrees meta C H" and a:"substitution meta (doms (Z@Y)) (results (Z@Y)) H s"
  using wit by (auto simp:witnesses_def)
 have b:"substitution meta (doms Z) (results Z) H ?w"
 proof -
  have h1:"!!x. H \<turnstile> s (meta x) : entry (Z@Y) x"
   using a by (simp add:substitution_def doms_def results_def decompose)
  have h2:"!!x. H \<turnstile> ?w (meta x) : entry Z x"
  proof -
   fix x show "H \<turnstile> ?w (meta x) : entry Z x"
    using h1[of x] h1[of "length (Z@Y)"]
    by (auto simp:truncateHH_def entry_def nth_append split:if_splits)
  qed
  show ?thesis using h2 a by (auto simp:substitution_def doms_def results_def decompose truncateHH_def; metis range_eqI)
 qed
 let ?J="world C (Z@replicate (length Y) (Atom 1))"
 have alt:"!!i. domains (world C Z i)=domains (?J i)"
  by (auto simp:world_def pick_def entry_def nth_append)
 have eq:"!!i. world C Z i=?J i ==> s i=?w i"
  by (auto simp:world_def pick_def entry_def nth_append truncateHH_def split:if_splits)
 have st:"!!L T a. typesOf (world C Z) [] L a T ==> typesOf ?J [] L a T ==>
    parS (length L) s (eraseT (length L) a)=parS (length L) ?w (eraseT (length L) a)"
  by (metis stable_term[where G="world C Z" and J="?J" and s=s and w="?w", OF alt eq])
 have old:"list_all (correctEq (world C Z)) Q" and new:"list_all (correctEq ?J) Q"
  using ok unfolding poolOk_def by (metis append_Nil2,blast)
 have same:"satisfies ?w Q = satisfies s Q"
  using old new
 proof (induction Q)
  case Nil then show ?case by simp
 next
  case (Cons q qs)
  obtain L T x y where q:"q=(L,T,x,y)" by (cases q) auto
  have t:"typesOf (world C Z) [] L x T" "typesOf ?J [] L x T"
    "typesOf (world C Z) [] L y T" "typesOf ?J [] L y T"
    using Cons.prems by (simp_all add:q)
  have ih:"satisfies ?w qs = satisfies s qs" using Cons.IH Cons.prems by simp
  show ?case by (simp only:q sat_cons ih matchesHH_def st[OF t(1,2)] st[OF t(3,4)])
 qed
 show ?thesis by (simp add:raw_sat h b same)
qed

section \<open>Admissible proofs\<close>

text \<open>The annotation checks pattern membership after the semantic
propagation of forced values. It does not invoke search or require the
existence of a successful execution.\<close>
definition guarded :: "env => types => sub => checkHH" where
 "guarded C V s Z Q L T a b U = ((EX Y. V=Z@Y) &
 U=constrain C Z Q L T a b & poolOk C Z ((L,T,a,b)#Q) &
 poolOk C Z U & fragment C Z U & matchesHH s L a b)"
definition admissibleHH where
 "admissibleHH C P X g V H s S = (wellTyped C P X g & witnesses C V H s &
 hh (guarded C V s) (map closeRule P) [] (alloc [] [] X []) g X [] V S)"
lemma erase_guard:
 "hh (guarded C V s) d L e g Z Q W S ==> hh (plain s) d L e g Z [] W []"
 by (induction rule:hh.induct) (auto intro:hh.intros simp:guarded_def plain_def)
theorem admissible_uniform:
 "admissibleHH C P X g V H s S ==> uniform C P X g V H s"
 unfolding admissibleHH_def uniform_def by (blast intro:erase_guard)

lemma transferHH:
 assumes w:"witnesses C V H s" and p:"EX Y. V=Z@Y"
 and a:"poolOk C Z ((L,T,x,y)#Q)" and b:"poolOk C Z (constrain C Z Q L T x y)"
 shows "satisfies s (constrain C Z Q L T x y) = (matchesHH s L x y & satisfies s Q)"
proof -
 obtain Y where Y:"V=Z@Y" using p by blast
 have h:"agrees meta C H" using w by (simp add:witnesses_def)
 show ?thesis using restrictHH[OF w[unfolded Y] a] restrictHH[OF w[unfolded Y] b]
  by (simp add:propagation_exact[OF h])
qed
lemma acceptHH:
 assumes w:"witnesses C V H s" and g:"guarded C V s Z Q L T a b U" and q:"satisfies s Q"
 shows "viable C Z (constrain C Z Q L T a b) & U=constrain C Z Q L T a b & satisfies s U"
proof -
 obtain Y where p:"V=Z@Y" using g unfolding guarded_def by blast
 have ok:"poolOk C Z U" and f:"fragment C Z U" and u:"U=constrain C Z Q L T a b"
  using g by (auto simp:guarded_def)
 have sat:"satisfies s U" using g transferHH[OF w,of Z L T a b Q] q unfolding guarded_def by blast
 have sol:"solves C Z U H (truncateHH Z (Z@Y) s)" using restrictHH[OF w[unfolded p] ok] sat by blast
 have t:"list_all (correctEq (world C Z)) U" using ok unfolding poolOk_def by (metis append_Nil2)
 show ?thesis using t sol sat f u unfolding viable_def solvable_def by blast
qed
section \<open>From proofs to runs\<close>

lemma prependHH:
 "move C x y ==> (move C)\<^sup>*\<^sup>* y z ==> (move C)\<^sup>*\<^sup>* x z"
 by (rule converse_rtranclp_into_rtranclp)
lemma realize:
 assumes w:"witnesses C V H s" and tree:"hh (guarded C V s) d L e g Z Q W S"
 and sat:"satisfies s Q"
 shows "satisfies s S & (move C)\<^sup>*\<^sup>* (St Z Q (F d L e g#gs)) (St W S gs)"
 using tree sat
proof (induction arbitrary:gs rule:hh.induct)
 case truth then show ?case by (auto intro:move.top)
next
 case equal
 then show ?case using acceptHH[OF w equal.hyps equal.prems] by (auto intro:move.eq)
next
 case (both d L e a Z Q M U b W S)
 note l = both.IH(1)[OF both.prems,of "F d L e b#gs"]
 note r = both.IH(2)[OF conjunct1[OF l],of gs]
 show ?case using conjunct1[OF r] prependHH[OF move.conjG rtranclp_trans[OF conjunct2[OF l] conjunct2[OF r]]] by blast
next
 case (backchain g p a X h b z d Z L Q e U W S)
 note k = acceptHH[OF w backchain.hyps(3) backchain.prems]
 note r = backchain.IH[OF conjunct2[OF conjunct2[OF k]],of gs]
 note m = move.resolve[OF backchain.hyps(1,2) conjunct1[OF k],of gs]
 show ?case using r m k by (metis prependHH)
qed (meson prependHH move.left move.right move.piG move.sigmaG move.localG)+

fun forestHH :: "checkHH => types => pool => (closure list,goal) frame list => types => pool => bool" where
 "forestHH R Z Q [] V S = (Z=V & Q=S)"
| "forestHH R Z Q (F d L e g#gs) V S =
 (EX W U. hh R d L e g Z Q W U & forestHH R W U gs V S)"
fun goodHH where
 "goodHH C V s S (St Z Q gs) = ((EX Y. V=Z@Y) & satisfies s Q & forestHH (guarded C V s) Z Q gs V S)"

section \<open>Reconstructing proofs from runs\<close>

lemma raw_pool:
 "poolOk C Z Q ==> scoped C Z L e E ==> scoped C Z L f B ==>
  typesOf (rigidEnv C) E [] a T ==> typesOf (rigidEnv C) B [] b T ==>
  poolOk C Z ((L,T,atL L e a,atL L f b)#Q)"
 unfolding poolOk_def by (auto intro:render_type[where B="[]",simplified])

lemma extract_test:
 assumes w:"witnesses C V H s" and p:"EX Y. V=Z@Y"
 and ok:"poolOk C Z ((L,T,a,b)#Q)" and u:"U=constrain C Z Q L T a b"
 and ok2:"poolOk C Z U" and v:"viable C Z U" and sat:"satisfies s U"
 shows "satisfies s Q & guarded C V s Z Q L T a b U"
 using assms transferHH[OF w p ok] unfolding guarded_def viable_def by blast
lemma reconstruct_step:
 assumes w:"witnesses C V H s" and m:"move C x y" and i:"invariant C x" and j:"goodHH C V s S y"
 shows "goodHH C V s S x"
 using m i j
proof (induction rule:move.induct)
 case (eq Z Q L T e a b d gs)
 obtain E where sc:"scoped C Z L e E" and ta:"typesOf (rigidEnv C) E [] a T"
  and tb:"typesOf (rigidEnv C) E [] b T" and q:"poolOk C Z Q"
  using eq.prems(1) by (auto simp:shapes)
 note k = extract_test[OF w _ raw_pool[OF q sc sc ta tb] refl pool_add[OF q sc sc ta tb] eq.hyps]
 show ?case using eq.prems(2) k by (simp only:goodHH.simps forestHH.simps; blast intro:hh.equal)
next
 case (resolve g p a X h b z d Z L Q e gs)
 obtain E where sc:"scoped C Z L e E" and u:"validG (rigidEnv C) E g"
   and q:"poolOk C Z Q" and db:"dbOk C Z L d"
   using resolve.prems(1) by auto
 obtain B where t:"scoped C Z L z B" and r:"typesOf (rigidEnv C) (X@B) [] h propT"
   using db resolve.hyps(2) unfolding dbOk_def by blast
 note raw = raw_pool[OF pool_ext[OF q] scope_ext[OF sc] scope_alloc[OF t] target_type[OF resolve.hyps(1) u] r]
 note ok = pool_add[OF pool_ext[OF q] scope_ext[OF sc] scope_alloc[OF t] target_type[OF resolve.hyps(1) u] r]
 note k = extract_test[OF w _ raw refl ok resolve.hyps(3)]
 have grow:"EX Y. V=Z@Y" using resolve.prems(2) by (auto simp:extend_def; metis append_assoc)
 show ?case using resolve.prems(2) k grow resolve.hyps(1,2)
  by (simp only:goodHH.simps forestHH.simps; blast intro:hh.backchain)
next
 case (sigmaG Z Q d L e A a gs)
 have grow:"EX Y. V=Z@Y" using sigmaG.prems(2) by (auto simp:extend_def; metis append_assoc)
 show ?case using sigmaG.prems(2) grow by (simp only:goodHH.simps forestHH.simps; blast intro:hh.witness)
qed (simp only:goodHH.simps forestHH.simps; blast intro:hh.truth hh.both hh.first hh.second hh.generic hh.imply)+

lemma reconstruct:
 assumes w:"witnesses C V H s" and sat:"satisfies s S"
 and run:"(move C)\<^sup>*\<^sup>* x (St V S [])" and i:"invariant C x"
 shows "goodHH C V s S x"
 using run i
 by (induction rule:converse_rtranclp_induct) (auto simp:sat intro:reconstruct_step[OF w] step_preservation)

section \<open>Correspondence and computed answers\<close>

theorem logical_sound:
 assumes p:"proves C P X g V S" and sol:"solves C V S H s"
 shows "admissibleHH C P X g V H s S"
proof -
 have w:"witnesses C V H s" and sat:"satisfies s S" using sol by (auto simp:witnesses_def raw_sat)
 have ty:"wellTyped C P X g" and run:"(move C)\<^sup>*\<^sup>* (initial P X g) (St V S [])"
  using p unfolding proves_def by auto
 show ?thesis using reconstruct[OF w sat run initial_ok[OF ty]] w ty
  by (auto simp:initial_def admissibleHH_def)
qed
theorem logical_complete:
 assumes a:"admissibleHH C P X g V H s S" and f:"fragment C V S"
 shows "proves C P X g V S & solves C V S H s"
proof -
 have t:"wellTyped C P X g" and w:"witnesses C V H s"
  and h:"hh (guarded C V s) (map closeRule P) [] (alloc [] [] X []) g X [] V S"
  using a unfolding admissibleHH_def by auto
 have sat:"satisfies s S" and r:"(move C)\<^sup>*\<^sup>* (initial P X g) (St V S [])"
  using realize[OF w h sat_nil,where gs="[]"] by (auto simp:initial_def)
 have sol:"solves C V S H s" using sat w by (simp add:raw_sat witnesses_def)
 have ok:"poolOk C V S" using reachable_safe[OF r] t by (simp add:typecheck_iff)
 have typed:"list_all (correctEq (world C V)) S" using ok unfolding poolOk_def by (metis append_Nil2)
 show ?thesis using t r f sol typed unfolding proves_def viable_def solvable_def by blast
qed

theorem correspondence:
 "(admissibleHH C P X g V H s S & fragment C V S) =
  (proves C P X g V S & solves C V S H s)"
 using logical_complete logical_sound by (metis proves_def viable_def)

theorem machine_uniform:
 "(V,S,K,m) : set (executeWam n C P X g) ==>
 uniform C P X g V (sig meta C K (results V)) m"
 by (drule wam_sound,rule admissible_uniform,rule logical_sound,blast,
     simp add:rawMGU_def target_agrees)

theorem computed_answer:
 "admissibleHH C P X g V H s S ==> fragment C V S ==>
  EX K m k d. substitution meta K (results V) H d &
  (ALL i<length X. s (meta i) \<simeq> parS 0 d (visible X m ! i)) &
  (ALL n>=k. (V,S,K,m):set (executeNaive n C P X g) & (V,S,K,m):set (executeWam n C P X g))"
 by (drule logical_complete, assumption, erule conjE, erule visible_factor, assumption)

ML \<open>
val _ = if null (Thm_Deps.all_oracles @{thms correspondence machine_uniform computed_answer admissible_uniform})
 then writeln "HOHH correspondence: no oracle dependencies" else error "Unexpected oracle dependency"
\<close>
end
