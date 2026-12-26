theory QuantifiedMachine imports PatternHH begin

section \<open>Uniform proofs to simultaneous path constraints\<close>

lemma match_read:
 "fixedQ s ==> matchesHH s LQ (litQ p u flexQ) (litQ p v (Bound 0)) ==>
  v=u@suffixQ vfQ 0 (argQ s)"
proof -
 assume h:"fixedQ s" and m:"matchesHH s LQ (litQ p u flexQ) (litQ p v (Bound 0))"
 have j:"inj vfQ" by (simp add:inj_def funId_def)
 show ?thesis by (rule cancelQ[OF j iffD1[OF matchQ[OF h] m]])
qed
lemma targetQ: "target (codeQ m g) p a ==> EX q u. g=Test q u & p=predId q & a=callQ q u (outputQ m)"
 by (cases g;auto)
lemma hhRead:
 "hh (plain s) d L e a Z Q V S ==> a=codeQ m g ==> L=LQ ==> e=frameQ m ==>
 set d=localQ m ` A ==> fixedQ s ==> holdsQ A g (suffixQ vfQ 0 (argQ s))"
proof (induction arbitrary:g A rule:hh.induct)
 case (backchain j p a X h b z d Z L Q e U V S)
 obtain q u where t:"g=Test q u" "p=predId q" "a=callQ q u (outputQ m)"
  using targetQ[OF backchain.hyps(1)[unfolded backchain.prems(1)]] by blast
 obtain v r where k:"(q,v,r):A" "X=[]" "h=callQ q v (inputQ m)" "b=codeQ m r" "z=frameQ m"
  using backchain.hyps(2)[unfolded backchain.prems(4) t(2)] by (auto simp:predId_def)
 have e1:"alloc Z L X z=frameQ m" by (simp add:k alloc_def)
 have h:"matchesHH s LQ (litQ q u flexQ) (litQ q v (Bound 0))"
  using backchain.hyps(3)[unfolded t(3) k(3) backchain.prems(2,3),unfolded e1[unfolded backchain.prems(2)]]
  by (simp only:plain_def rendered_output rendered_input; blast)
 have eq:"v=u@suffixQ vfQ 0 (argQ s)" by (rule match_read[OF backchain.prems(5) h])
 show ?case unfolding t(1)
  by (rule holdsQ.testQ[OF k(1)[unfolded eq]],rule backchain.IH[OF k(4) backchain.prems(2) e1 backchain.prems(4,5)])
next
 case imply then show ?case by (cases g; auto intro:holdsQ.ruleQ)
next
 case both then show ?case by (cases g; auto intro:holdsQ.joinQ)
next
 case first then show ?case by (cases g; auto intro:holdsQ.leftQ)
next
 case second then show ?case by (cases g; auto intro:holdsQ.rightQ)
next
 case truth then show ?case by (cases g; auto intro:holdsQ.winQ)
next
 case equal then show ?case by (cases g; auto)
next
 case generic then show ?case by (cases g; auto)
next
 case witness then show ?case by (cases g; auto)
qed


lemma hhAll: "hh R d L e (AllG T g) Z Q V S ==> hh R d (T#L) (Eigen (length L)#e) g Z Q V S"
 by (erule hh.cases) auto
lemma hhEx: "hh R d L e (ExG T g) Z Q V S ==> hh R d L (alloc Z L [T] e) g (extend Z L [T]) Q V S"
 by (erule hh.cases) auto
lemma uniform_read:
 "uniform sigQ [] [] (queryQ m g) V H s ==> holdsQ {} g (suffixQ vfQ 0 (argQ s))"
proof -
 assume a:"uniform sigQ [] [] (queryQ m g) V H s"
 have fx:"fixedQ s" using a even_meta unfolding uniform_def witnesses_def substitution_def by blast
 have h:"hh (plain s) [] [] [] (queryQ m g) [] [] V []" using a by (simp add:uniform_def alloc_def)
 have r:"hh (plain s) [] LQ (frameQ m) (codeQ m g) ZQ [] V []"
 proof (cases m)
  case FirstQ show ?thesis using hhEx[OF hhAll[OF h[unfolded FirstQ queryQ.simps]]] by (simp add:FirstQ alloc_def extend_def)
 next
  case HigherQ show ?thesis using hhAll[OF hhEx[OF h[unfolded HigherQ queryQ.simps]]] by (simp add:HigherQ alloc_def extend_def)
 qed
 show ?thesis by (rule hhRead[OF r refl refl refl _ fx],simp)
qed

section \<open>Realizing a path at every occurrence of the variable\<close>

abbreviation runQ where
 "runQ w m d g Q S == hh (guarded sigQ ZQ (solutionQ w)) d LQ (frameQ m) (codeQ m g) ZQ Q ZQ S"

lemma hhWrite:
 "holdsQ A g w ==> set d=localQ m ` A ==> readyQ w Q ==>
  EX S. readyQ w S & runQ w m d g Q S"
proof (induction arbitrary:d Q rule:holdsQ.induct)
 case winQ then show ?case by (auto intro:hh.truth)
next
 case (joinQ A g w h)
 obtain M where a:"readyQ w M" "runQ w m d g Q M" using joinQ.IH(1)[OF joinQ.prems] by blast
 show ?case using joinQ.IH(2)[OF joinQ.prems(1) a(1)]
  by (auto simp only:codeQ.simps intro:hh.both[OF a(2)])
next
 case leftQ show ?case unfolding codeQ.simps using leftQ.IH[OF leftQ.prems] by (blast intro:hh.first)
next
 case rightQ show ?case unfolding codeQ.simps using rightQ.IH[OF rightQ.prems] by (blast intro:hh.second)
next
 case (ruleQ p v b A g w)
 have a:"set (localQ m (p,v,b)#d)=localQ m ` insert (p,v,b) A" by (simp add:ruleQ.prems)
 show ?case using ruleQ.IH[OF a ruleQ.prems(2)]
  by (auto simp only:codeQ.simps localQ.simps intro:hh.imply)
next
 case (testQ p u w b A)
 let ?S="constrain sigQ ZQ Q LQ propT (litQ p u flexQ) (litQ p (u@w) (Bound 0))"
 have h:"localQ m (p,u@w,b):set d" unfolding testQ.prems(1) by (rule imageI[OF testQ.hyps(1)])
 have a:"guarded sigQ ZQ (solutionQ w) ZQ Q LQ propT (litQ p u flexQ) (litQ p (u@w) (Bound 0)) ?S & readyQ w ?S"
  by (rule advanceQ[OF testQ.prems(2)])
 have z:"extend ZQ LQ []=ZQ" by (simp add:extend_def)
 have e:"alloc ZQ LQ [] (frameQ m)=frameQ m" by (simp add:alloc_def)
 obtain T where t:"readyQ w T" "runQ w m d b ?S T"
  using testQ.IH[OF testQ.prems(1) conjunct2[OF a]] by blast
 show ?case
  apply (rule exI[where x=T],rule conjI[OF t(1)])
  apply (rule hh.backchain[OF _ h[unfolded localQ.simps],where a="callQ p u (outputQ m)" and U="?S"])
    apply simp
   apply (simp only:e z rendered_input rendered_output conjunct1[OF a])
  apply (simp only:e z,rule t(2))
  done
qed

lemma startQ: "runQ w m [] g [] S ==>
 hh (guarded sigQ ZQ (solutionQ w)) [] [] [] (queryQ m g) [] [] ZQ S"
 apply (cases m)
  apply (simp only:queryQ.simps)
  apply (rule hh.generic,rule hh.witness,simp add:alloc_def extend_def)
 apply (simp only:queryQ.simps)
 apply (rule hh.witness,rule hh.generic,simp add:alloc_def extend_def)
 done
lemma admissibleQ:
 assumes h:"holdsQ {} g w"
 shows "EX S. admissibleHH sigQ [] [] (queryQ m g) ZQ (world sigQ ZQ) (solutionQ w) S & fragment sigQ ZQ S"
proof -
 have a:"readyQ w []" by (simp add:readyQ_def Miller_def presentation_def meta_inj poolOk_def)
 obtain S where k:"readyQ w S" "runQ w m [] g [] S" using hhWrite[OF h _ a,where d="[]" and m=m] by auto
 show ?thesis using startQ[OF k(2)] k(1) solution_witness[of w]
  by (intro exI[where x=S],simp add:admissibleHH_def alloc_def typedQ solution_witness readyQ_def)
qed

context wordHH begin
theorem quantified_uniform:
 "U {} (formulaQ m g) = (EX V H s. uniform sigQ [] [] (queryQ m g) V H s)"
 unfolding u_paths by (intro iffI,elim exE,drule admissibleQ[where m=m],blast intro:admissible_uniform,
    elim exE,drule uniform_read,blast)
theorem quantified_sound:
 "(V,S,K,s):set (executeWam n sigQ [] [] (queryQ m g)) ==> LJ {} (formulaQ m g)"
 unfolding lj_paths by (drule machine_uniform,drule uniform_read,blast)
theorem quantified_complete:
 "LJ {} (formulaQ m g) ==>
  EX S K s k. ALL n>=k. (ZQ,S,K,s):set (executeWam n sigQ [] [] (queryQ m g)) &
    (ZQ,S,K,s):set (executeNaive n sigQ [] [] (queryQ m g))"
 unfolding lj_paths by (elim exE,drule admissibleQ[where m=m],elim exE conjE,drule computed_answer,assumption,blast)
theorem quantified_machine_iff:
 "LJ {} (formulaQ m g) = (EX n V S K s. (V,S,K,s):set (executeWam n sigQ [] [] (queryQ m g)))"
 by (intro iffI,drule quantified_complete,elim exE,drule spec,erule impE,rule order_refl,
     blast,elim exE,erule quantified_sound)

ML \<open>
val _ = if null (Thm_Deps.all_oracles @{thms quantified_uniform quantified_machine_iff quantified_complete})
 then writeln "Quantified HH: no oracle dependencies" else error "Unexpected oracle dependency"
\<close>
end
end
