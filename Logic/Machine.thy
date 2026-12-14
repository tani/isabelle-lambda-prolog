theory Machine imports Search Bytecode begin
fun enter where
 "enter C d L t Z Q gs (Allocate X h b z) =
  (let W=extend Z L X; f=alloc Z L X z; R=constrain C W Q L propT t (arg L f h) in
   if acceptsV (backend C W R) then [St W R (F d L f b#gs)] else [])"
fun tick :: "env \<Rightarrow> vm \<Rightarrow> vm list" where
 "tick C (St Z Q [])=[]"
| "tick C (St Z Q (F d L e Proceed#gs))=[St Z Q gs]"
| "tick C (St Z Q (F d L e (Unify T a b)#gs))=
  (let R=constrain C Z Q L T (arg L e a) (arg L e b) in
    if acceptsV (backend C Z R) then [St Z R gs] else [])"
| "tick C (St Z Q (F d L e (Seq a b)#gs))=[St Z Q (F d L e a#F d L e b#gs)]"
| "tick C (St Z Q (F d L e (TryElse a b)#gs))=[St Z Q (F d L e a#gs),St Z Q (F d L e b#gs)]"
| "tick C (St Z Q (F d L e (NewName A a)#gs))=[St Z Q (F d (A#L) (Eigen (length L)#e) a#gs)]"
| "tick C (St Z Q (F d L e (NewVar A a)#gs))=[St (extend Z L [A]) Q (F d L (alloc Z L [A] e) a#gs)]"
| "tick C (St Z Q (F d L e (Augment p X h b a)#gs))=[St Z Q (F (insertB p (Allocate X h b e) d) L e a#gs)]"
| "tick C (St Z Q (F d L e (Execute p t)#gs))=
    concat (map (enter C d L (arg L e t) Z Q gs) (lookupT (fst d) (path p)))"
| "tick C (St Z Q (F d L e (MetaCall t)#gs))=
    concat (map (enter C d L (arg L e t) Z Q gs) (snd d))"

lemma enter_correct:
  "enter u (link d) l xs s i (map encF gs) (assemble c) =
    map enc (fire u d l xs s i gs c)"
  by (cases c) (simp add: Let_def split: option.splits)

lemma dispatch_correct:
  "concat (map (enter u (link d) l xs s i (map encF gs)) (map assemble cs)) =
     map enc (concat (map (fire u d l xs s i gs) cs))"
  by (induction cs) (auto simp: enter_correct)

theorem lockstep: "tick u (enc c) = map enc (step u c)"
  by (induction u c rule: step.induct)
     (simp_all add: Let_def dispatch_correct del: map_map split: option.splits)

type_synonym choices = "(nat \<times> vm) list"
fun weight :: "env \<Rightarrow> nat \<Rightarrow> vm \<Rightarrow> nat" where
  "weight u 0 c = 1"
| "weight u (Suc n) c = Suc (sum_list (map (weight u n) (tick u c)))"

definition potential :: "env \<Rightarrow> choices \<Rightarrow> nat" where
  "potential u cs = sum_list (map (\<lambda>(n,c). weight u n c) cs)"

text \<open>A choice saves the previous heap of bindings and continuation by
  sharing immutable data. Restoring a choice needs no destructive untrail.
  The cost function is used only for termination, never evaluated by drive.\<close>
function drive :: "env \<Rightarrow> choices \<Rightarrow> answer list \<Rightarrow> answer list" where
  "drive u [] acc = rev acc"
| "drive u ((0,c)#cs) acc = drive u cs acc"
| "drive u ((Suc n,St s i [])#cs) acc = drive u cs (rev (finish u s i) @ acc)"
| "drive u ((Suc n,St s i (g#gs))#cs) acc =
     drive u (map (Pair n) (tick u (St s i (g#gs))) @ cs) acc"
  by pat_completeness auto
termination
  by (relation "measure (\<lambda>(u,cs,acc). potential u cs)")
     (auto simp: potential_def comp_def)

fun result :: "env \<Rightarrow> nat \<Rightarrow> vm \<Rightarrow> answer list" where
  "result u 0 c = []"
| "result u (Suc n) (St s i gs) = (if gs=[] then finish u s i
    else concat (map (result u n) (tick u (St s i gs))))"

lemma stack_correct:
  "drive u cs acc = rev acc @ concat (map (\<lambda>(n,c). result u n c) cs)"
  by (induction u cs acc rule: drive.induct) (simp_all add: comp_def)

lemma result_correct: "result u n (enc c) = naive n u c"
proof (induction n arbitrary: c)
  case 0 then show ?case by simp
next
  case (Suc n)
  obtain s i gs where h: "c = St s i gs" by (cases c) auto
  have t: "tick u (St s i (map encF gs)) = map enc (step u (St s i gs))"
    using lockstep[of u "St s i gs"] by simp
  show ?case by (simp add: h t comp_def Suc.IH)
qed

definition wam :: "nat \<Rightarrow> env \<Rightarrow> vm \<Rightarrow> answer list" where
  "wam n u v = drive u [(n,v)] []"

theorem same_answers: "wam n u (enc c) = naive n u c"
 by (simp add:wam_def stack_correct result_correct)
definition boot where "boot I X g=St X [] [F I [] (alloc [] [] X []) (compile g)]"
definition executeWam where
 "executeWam n C P X g=(if typecheck C P X g then wam n C (boot (link (map closeRule P)) X g) else [])"
theorem identical: "executeWam n C P X g=executeNaive n C P X g"
 unfolding executeWam_def executeNaive_def by (simp add:same_answers[symmetric] initial_def boot_def)
end
