theory PatternHH imports QuantifiedHH HOHH begin

section \<open>Native code and raising\<close>

definition funId :: "nat=>nat" where "funId j = 2*j"
definition predId :: "nat=>nat" where "predId p = 2*p+1"
definition sigQ :: env where
 "sigQ i = (if even (i div 2) then funcQ else Arr dataQ propT)"
lemma sig_fun[simp]: "sigQ (2*funId j)=funcQ" by (simp add:sigQ_def funId_def)
lemma sig_pred[simp]: "sigQ (2*predId p)=Arr dataQ propT" by (simp add:sigQ_def predId_def)

fun termQ :: "(nat=>nat) => pathQ => expr => expr" where
 "termQ f [] x=x"
| "termQ f (j#v) x=Apply (Global (f j)) (termQ f v x)"
abbreviation callQ where "callQ p u x == Apply (Global (predId p)) (termQ funId u x)"
fun inputQ where "inputQ FirstQ=Slot 1" | "inputQ HigherQ=Slot 0"
fun outputQ where "outputQ FirstQ=Slot 0" | "outputQ HigherQ=Apply (Slot 1) (Slot 0)"
fun codeQ where
 "codeQ m Win=Done"
| "codeQ m (Test p u)=Call (predId p) (callQ p u (outputQ m))"
| "codeQ m (JoinQ g h)=Both (codeQ m g) (codeQ m h)"
| "codeQ m (ChoiceQ g h)=Either (codeQ m g) (codeQ m h)"
| "codeQ m (RuleQ p v b g)=Local (predId p) [] (callQ p v (inputQ m)) (codeQ m b) (codeQ m g)"
fun queryQ where
 "queryQ FirstQ g=AllG dataQ (ExG dataQ (codeQ FirstQ g))"
| "queryQ HigherQ g=ExG funcQ (AllG dataQ (codeQ HigherQ g))"
fun slotsQ where "slotsQ FirstQ=[dataQ,dataQ]" | "slotsQ HigherQ=[dataQ,funcQ]"
fun frameQ where
 "frameQ FirstQ=[Logic 0 1,Eigen 0]"
| "frameQ HigherQ=[Eigen 0,Logic 0 0]"
abbreviation LQ where "LQ == [dataQ]"
abbreviation ZQ where "ZQ == [funcQ]"
abbreviation flexQ where "flexQ == Apply (Global (meta 0)) (Bound 0)"
abbreviation cfQ where "cfQ j == 2*funId j"
abbreviation cpQ where "cpQ p == 2*predId p"
abbreviation litQ where "litQ p u x == Apply (Global (cpQ p)) (termQ cfQ u x)"
fun localQ where
 "localQ m (p,v,b)=Cl (predId p) [] (callQ p v (inputQ m)) (codeQ m b) (frameQ m)"

lemma input_type: "infer (rigidEnv sigQ) (slotsQ m) [] (inputQ m)=Some dataQ"
 by (cases m; simp)
lemma output_type: "infer (rigidEnv sigQ) (slotsQ m) [] (outputQ m)=Some dataQ"
 by (cases m; simp)
lemma term_type:
 "infer (rigidEnv sigQ) E [] x=Some dataQ ==> infer (rigidEnv sigQ) E [] (termQ funId u x)=Some dataQ"
 by (induction u; simp add:rigidEnv_def sigQ_def funId_def)
lemma call_type:
 "infer (rigidEnv sigQ) E [] x=Some dataQ ==> infer (rigidEnv sigQ) E [] (callQ p u x)=Some propT"
 by (drule term_type[where u=u],simp add:rigidEnv_def sigQ_def predId_def)
lemma checkQ: "checkG (rigidEnv sigQ) (slotsQ m) (codeQ m g)"
 by (induction g; simp only:codeQ.simps checkG.simps lead.simps call_type[OF input_type] call_type[OF output_type] append_Nil; simp)
lemma typedQ: "wellTyped sigQ [] [] (queryQ m g)"
 using checkQ[of m g] by (cases m; simp add:wellTyped_def goal_iff[symmetric])

lemma renderTerm: "atL L e (termQ funId u x)=termQ cfQ u (atL L e x)"
 by (induction u) simp_all
lemma rendered_input: "atL LQ (frameQ m) (callQ p v (inputQ m))=litQ p v (Bound 0)"
 by (simp only:render.simps renderTerm, cases m; simp)
lemma rendered_output: "atL LQ (frameQ m) (callQ p u (outputQ m))=litQ p u flexQ"
 by (simp only:render.simps renderTerm, cases m; simp)

section \<open>Matching a single shared substitution\<close>

abbreviation fixedQ where "fixedQ s == (ALL p. s (2*p)=Var (2*p))"
abbreviation vfQ where "vfQ j == Suc (cfQ j)"
abbreviation argQ where "argQ s == abs_qt (rn ((+) 1) (s (meta 0)) \<degree> Var 0)"
lemma onTerm:
 "fixedQ s ==> abs_qt (parS 1 s (eraseT 1 (termQ cfQ u x))) =
  pathT vfQ u (abs_qt (parS 1 s (eraseT 1 x)))"
 by (induction u) (simp_all add:qa.abs_eq[symmetric] symb.abs_eq[symmetric])
lemma matchQ:
 "fixedQ s ==> matchesHH s LQ (litQ p u flexQ) (litQ p v (Bound 0)) =
  (pathT vfQ u (argQ s)=pathT vfQ v (symb 0))"
 unfolding matchesHH_def
 apply (simp only:list.size One_nat_def[symmetric] abs_conv[symmetric])
 apply (simp only:eraseT.simps parS.simps qa.abs_eq[symmetric] onTerm)
 by (simp add:onTerm[simplified] qa.abs_eq[symmetric] symb.abs_eq[symmetric])
definition solutionQ where
 "solutionQ w i=(if i=meta 0 then lambdaPath cfQ w else Var i)"
lemma even_meta: "2*p ~: range meta" unfolding meta_def by (auto;presburger)
lemma sol_fixed: "fixedQ (solutionQ w)"
 using even_meta by (auto simp:solutionQ_def meta_def;presburger)
lemma shiftPath:
 "rn (up ((+) 1)) (rawPath (\<lambda>j. Suc (cfQ j)) w (Var 0))=
  rawPath (\<lambda>j. Suc (vfQ j)) w (Var 0)"
 by (induction w; simp)
lemma arg_sol: "argQ (solutionQ w)=pathT vfQ w (symb 0)"
 using lambda_app[of vfQ w "symb 0"]
 by (simp only:solutionQ_def if_True HOL.refl lambdaPath_def rn.simps shiftPath qa.abs_eq symb.abs_eq)
lemma solution_matches:
 "matchesHH (solutionQ w) LQ (litQ p u flexQ) (litQ p (u@w) (Bound 0))"
 by (simp only:matchQ[OF sol_fixed] path_append arg_sol)

lemma solution_witness: "witnesses sigQ ZQ (world sigQ ZQ) (solutionQ w)"
proof -
 have a:"agrees meta sigQ (world sigQ ZQ)" by (auto simp:world_eq agrees_def sig_def)
 have f:"!!j. world sigQ ZQ (cfQ j)=funcQ" by (simp add:world_fixed rigidEnv_def)
 have ty:"world sigQ ZQ \<turnstile> lambdaPath cfQ w : funcQ" by (rule lambda_type[where G="world sigQ ZQ" and f=cfQ,OF f])
 have v:"world sigQ ZQ \<turnstile> solutionQ w (meta i) : telescope (doms ZQ i) (Atom (results ZQ i))" for i
  apply (cases i)
   apply (simp only:solutionQ_def if_True,use ty in \<open>simp add:doms_def entry_def results_def\<close>)
  apply (simp only:solutionQ_def if_not_P doms_def results_def)
  apply (simp add:entry_def meta_def)
  apply (rule typing.Var)
  apply (simp add:world_def pick_def entry_def indexD_def meta_def)
  done
 show ?thesis unfolding witnesses_def substitution_def by (intro conjI a allI impI v,auto simp:solutionQ_def)
qed

section \<open>Pattern closure under propagation\<close>

abbreviation wfQ where "wfQ a T == cp sigQ (doms ZQ) (results ZQ) LQ a T"
definition exactQ where
 "exactQ x T = (EX a. wfQ a T & clean meta a & eraseT 1 x=codeD meta 1 a)"
lemma exact_bound: "exactQ (Bound 0) dataQ"
proof -
 have h:"cr sigQ (doms ZQ) (results ZQ) LQ (BoundC 0) (LQ!0)" by (rule cBound,simp)
 show ?thesis unfolding exactQ_def using cBase[OF h[simplified]]
  by (intro exI[where x="BoundC 0"],simp)
qed
lemma exact_flex: "exactQ flexQ dataQ"
proof -
 have h:"wfQ (Flex 0 [0]) (Atom (results ZQ 0))" by (rule cFlex, simp, simp add:args_def doms_def entry_def)
 show ?thesis unfolding exactQ_def
  by (rule exI[where x="Flex 0 [0]"],use h in \<open>simp add:results_def entry_def\<close>)
qed
lemma exact_app:
 assumes t:"sigQ (2*p)=Arr dataQ (Atom k)" and e:"exactQ x dataQ"
 shows "exactQ (Apply (Global (2*p)) x) (Atom k)"
proof -
 obtain a where a:"wfQ a dataQ" "clean meta a" "eraseT 1 x=codeD meta 1 a" using e unfolding exactQ_def by blast
 have r:"cr sigQ (doms ZQ) (results ZQ) LQ (ConstC (2*p)) (sigQ (2*p))" by (rule cConst)
 have h:"wfQ (ApplyC (ConstC (2*p)) a) (Atom k)" by (rule cBase,rule cApp[OF r[unfolded t] a(1)])
 show ?thesis unfolding exactQ_def by (rule exI[where x="ApplyC (ConstC (2*p)) a"],simp only:eraseT.simps codeD.simps clean.simps h a even_meta list.size One_nat_def[symmetric],simp)
qed
lemma exact_lit: "exactQ x dataQ ==> exactQ (litQ p u x) propT"
proof -
 assume h:"exactQ x dataQ"
 have t:"exactQ (termQ cfQ u x) dataQ"
  by (induction u; simp only:termQ.simps; (rule h | rule exact_app[OF sig_fun],assumption))
 show ?thesis by (rule exact_app[OF sig_pred t])
qed

lemma accept_conv:
 assumes t:"typesOf (world sigQ ZQ) [] LQ x propT" and e:"exactQ y propT"
 and v:"eraseT 1 x \<simeq> eraseT 1 y"
 shows "accepts sigQ (doms ZQ) (results ZQ) LQ propT (eraseT 1 x)"
proof -
 obtain a where a:"wfQ a propT" "clean meta a" "eraseT 1 y=codeD meta 1 a" using e unfolding exactQ_def by blast
 have b:"ctx LQ (sig meta sigQ (doms ZQ) (results ZQ)) \<turnstile> eraseT 1 x : propT"
  using checked_term[OF t refl] by (simp add:world_eq)
 have u:"ctx LQ (sig meta sigQ (doms ZQ) (results ZQ)) \<turnstile> codeD meta 1 a : propT"
  using code_type(1)[OF meta_inj a(1,2)] by simp
 have n:"nf (eraseT 1 x)=nf (codeD meta 1 a)" by (rule nf_unique[OF nf_correct[OF b] nf_correct[OF u] v[unfolded a(3)]])
 show ?thesis unfolding accepts_iff[OF b] represents_def by (rule exI[where x=a],intro conjI,rule a(1),rule a(2),rule b,use n in simp)
qed
abbreviation propQ where
 "propQ Q == propagate (length ZQ) (world sigQ ZQ) (frozen sigQ ZQ Q)"
lemma prop_even: "propQ Q (Global (2*p))=Global (2*p)"
 by (simp add:meta_def; auto; presburger)
lemma prop_term: "propQ Q (termQ cfQ u x)=termQ cfQ u (propQ Q x)"
 by (induction u) (simp_all only:termQ.simps propagate.simps(2) prop_even)
lemma termFixed:
 "fixedQ s ==> parS 1 s (eraseT 1 x)=eraseT 1 x ==>
  parS 1 s (eraseT 1 (litQ p u x))=eraseT 1 (litQ p u x)"
 by (induction u; simp_all)
lemma propagated_flex:
 assumes f:"frozen sigQ ZQ Q (meta 0)=Some t"
 shows "parS 1 (solutionQ w) (eraseT 1 (propQ Q flexQ))=eraseT 1 (propQ Q flexQ)"
proof -
 have r:"rigid 0 t" using frozen_ok[OF f] by (simp add:forced_def)
 have u:"rigid 1 (rn ((+) 1) t)" using shifted_rigid[OF r,of 1] by (simp only:add_0_left not_less_zero if_False)
 have s:"substitution meta (doms ZQ) (results ZQ) (world sigQ ZQ) (solutionQ w)"
  using solution_witness[of w] by (simp add:witnesses_def)
 have z:"parS 1 (solutionQ w) (rn ((+) 1) t)=rn ((+) 1) t" by (rule rigid_fix[OF s u])
 have q:"eraseT 1 (quoteD G 0 A t)=rn ((+) 1) t" for G A using quote_erase[of 0 1 G A t] by (simp only:add_0_left not_less_zero if_False)
 show ?thesis using z f q[of "world sigQ ZQ" "world sigQ ZQ (meta 0)"] by (simp add:f)
qed

lemma lit_type:
 assumes t:"typesOf (world sigQ (ZQ@Y)) [] LQ x dataQ"
 shows "typesOf (world sigQ (ZQ@Y)) [] LQ (litQ p u x) propT"
proof -
 have b:"typesOf (world sigQ (ZQ@Y)) [] LQ (termQ cfQ u x) dataQ"
  using t by (induction u; simp add:infer_iff[symmetric] world_fixed rigidEnv_def)
 show ?thesis using b by (simp add:infer_iff[symmetric] world_fixed rigidEnv_def)
qed
lemma flex_type: "typesOf (world sigQ (ZQ@Y)) [] LQ flexQ dataQ"
 by (simp add:infer_iff[symmetric] world_meta)
lemma bound_type: "typesOf (world sigQ (ZQ@Y)) [] LQ (Bound 0) dataQ"
 by (simp add:infer_iff[symmetric])

definition readyQ where
 "readyQ w Q = (poolOk sigQ ZQ Q & fragment sigQ ZQ Q & satisfies (solutionQ w) Q)"
lemma allConsQ: "list_all P (x#xs) = (P x & list_all P xs)" by simp
lemma pattern_consQ:
 assumes r:"readyQ w Q" and t:"poolOk sigQ ZQ ((LQ,propT,x,y)#Q)"
 and e:"exactQ y propT" and h:"exactQ x propT | eraseT 1 x \<simeq> eraseT 1 y"
 shows "fragment sigQ ZQ ((LQ,propT,x,y)#Q)"
proof -
 have k:"list_all (correctEq (world sigQ ZQ)) ((LQ,propT,x,y)#Q)"
  using t unfolding poolOk_def by (metis append_Nil2)
 then have a:"typesOf (world sigQ ZQ) [] LQ x propT" and b:"typesOf (world sigQ ZQ) [] LQ y propT"
  and c:"list_all (correctEq (world sigQ ZQ)) Q" by auto
 have l:"list_all (patterned sigQ ZQ) (map eraseEq Q)"
  using r unfolding readyQ_def pattern_guard[OF c] by blast
 have ax:"accepts sigQ (doms ZQ) (results ZQ) LQ propT (eraseT 1 x)"
  using h by (meson accept_conv[OF a] e rtranclp.rtrancl_refl)
 show ?thesis unfolding pattern_guard[OF k,symmetric] using l ax accept_conv[OF b e rtranclp.rtrancl_refl]
  by simp
qed
lemma advanceQ:
 fixes p :: nat and u :: pathQ
 assumes r:"readyQ w Q"
 defines "a == litQ p u flexQ" and "b == litQ p (u@w) (Bound 0)"
 defines "S == constrain sigQ ZQ Q LQ propT a b"
 shows "guarded sigQ ZQ (solutionQ w) ZQ Q LQ propT a b S & readyQ w S"
proof -
 have ok:"poolOk sigQ ZQ Q" and sat:"satisfies (solutionQ w) Q" using r by (auto simp:readyQ_def)
 have ta:"!!Y. typesOf (world sigQ (ZQ@Y)) [] LQ a propT" unfolding a_def by (rule lit_type[OF flex_type])
 have tb:"!!Y. typesOf (world sigQ (ZQ@Y)) [] LQ b propT" unfolding b_def by (rule lit_type[OF bound_type])
 have before:"poolOk sigQ ZQ ((LQ,propT,a,b)#Q)" using ok by (simp only:poolOk_def allConsQ correctEq.simps ta tb; blast)
 have after:"poolOk sigQ ZQ S" unfolding S_def constrain_def poolOk_def
  using ok[unfolded poolOk_def] by (simp only:Let_def allConsQ correctEq.simps,blast intro:propagated_type[OF ta] propagated_type[OF tb])
 have m:"matchesHH (solutionQ w) LQ a b" unfolding a_def b_def by (rule solution_matches)
 have satS:"satisfies (solutionQ w) S" using transferHH[OF solution_witness _ before after[unfolded S_def],of w] sat m
  by (simp add:S_def)
 have pi:"propQ Q (Bound 0)=Bound 0" by simp
 have s:"S=(LQ,propT,litQ p u (propQ Q flexQ),b)#Q"
  unfolding S_def constrain_def a_def b_def
  by (simp only:Let_def propagate.simps(2) pi prop_even prop_term)
 have h:"exactQ (litQ p u (propQ Q flexQ)) propT |
     eraseT 1 (litQ p u (propQ Q flexQ)) \<simeq> eraseT 1 b"
 proof (cases "frozen sigQ ZQ Q (meta 0)")
  case None
  have "propQ Q flexQ=flexQ" using None by simp
  then show ?thesis by (rule_tac disjI1,metis exact_lit exact_flex)
 next
  case (Some t)
  have z:"parS 1 (solutionQ w) (eraseT 1 b)=eraseT 1 b"
   unfolding b_def by (rule termFixed[OF sol_fixed],simp)
  have r1:"matchesHH (solutionQ w) LQ (litQ p u (propQ Q flexQ)) b" using satS[unfolded s sat_cons] by blast
  have len:"length LQ=1" by simp
  have r2:"parS 1 (solutionQ w) (eraseT 1 (litQ p u (propQ Q flexQ)))=eraseT 1 (litQ p u (propQ Q flexQ))"
   by (rule termFixed[OF sol_fixed propagated_flex[OF Some]])
  show ?thesis by (rule disjI2,rule r1[unfolded matchesHH_def len r2 z])

 qed
 have pat:"fragment sigQ ZQ S" unfolding s
  by (rule pattern_consQ[OF r after[unfolded s] _ h], unfold b_def,rule exact_lit[OF exact_bound])
 show ?thesis unfolding guarded_def readyQ_def using before after pat satS m S_def by blast
qed
end
