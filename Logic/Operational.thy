theory Operational imports Specialize begin
datatype closure = Cl nat types expr goal frameEnv
datatype ('d,'g) frame = F 'd types frameEnv 'g
datatype ('d,'g) config = St types pool "('d,'g) frame list"
type_synonym state = "(closure list,goal) config"
fun closeRule where "closeRule (Rule p X h b)=Cl p X h b []"
definition initial :: "db \<Rightarrow> types \<Rightarrow> goal \<Rightarrow> state" where
 "initial P X a=St X [] [F (map closeRule P) [] (alloc [] [] X []) a]"
fun target where
 "target (Call p t) q a = (p=q \<and> t=a)"
| "target (Dyn t) q a=(t=a)"
| "target _ _ _=False"
abbreviation atL where "atL L e t \<equiv> render (length L) e t"

text \<open>An unbounded leftmost constraint semantics. A branch carries a
  conjunction of typed equations. A transition tests existence of a
  solution, never a particular representative of a principal answer.\<close>
inductive move :: "env \<Rightarrow> state \<Rightarrow> state \<Rightarrow> bool" for C where
 top: "move C (St Z Q (F d L e Done#gs)) (St Z Q gs)"
| eq: "viable C Z (constrain C Z Q L T (atL L e a) (atL L e b)) \<Longrightarrow>
 move C (St Z Q (F d L e (Eq T a b)#gs)) (St Z (constrain C Z Q L T (atL L e a) (atL L e b)) gs)"
| conjG: "move C (St Z Q (F d L e (Both a b)#gs)) (St Z Q (F d L e a#F d L e b#gs))"
| left: "move C (St Z Q (F d L e (Either a b)#gs)) (St Z Q (F d L e a#gs))"
| right: "move C (St Z Q (F d L e (Either a b)#gs)) (St Z Q (F d L e b#gs))"
| piG: "move C (St Z Q (F d L e (AllG A a)#gs))
     (St Z Q (F d (A#L) (Eigen (length L)#e) a#gs))"
| sigmaG: "move C (St Z Q (F d L e (ExG A a)#gs))
     (St (extend Z L [A]) Q (F d L (alloc Z L [A] e) a#gs))"
| localG: "move C (St Z Q (F d L e (Local p X h b a)#gs))
     (St Z Q (F (Cl p X h b e#d) L e a#gs))"
| resolve: "target g p a \<Longrightarrow> Cl p X h b z\<in>set d \<Longrightarrow>
   viable C (extend Z L X) (constrain C (extend Z L X) Q L propT (atL L e a) (atL L (alloc Z L X z) h)) \<Longrightarrow>
   move C (St Z Q (F d L e g#gs))
    (St (extend Z L X) (constrain C (extend Z L X) Q L propT (atL L e a) (atL L (alloc Z L X z) h))
      (F d L (alloc Z L X z) b#gs))"

definition proves where
 "proves C P X g Z Q \<longleftrightarrow> wellTyped C P X g \<and>
   (move C)\<^sup>*\<^sup>* (initial P X g) (St Z Q []) \<and> viable C Z Q"

fun predOf where "predOf (Cl p X h b z)=p"
fun fire where
 "fire C d L t Z Q gs (Cl p X h b z) =
  (let W=extend Z L X; f=alloc Z L X z; R=constrain C W Q L propT t (atL L f h) in
   if acceptsV (backend C W R) then [St W R (F d L f b#gs)] else [])"
fun step :: "env \<Rightarrow> state \<Rightarrow> state list" where
 "step C (St Z Q [])=[]"
| "step C (St Z Q (F d L e Done#gs))=[St Z Q gs]"
| "step C (St Z Q (F d L e (Eq T a b)#gs))=
  (let R=constrain C Z Q L T (atL L e a) (atL L e b) in
    if acceptsV (backend C Z R) then [St Z R gs] else [])"
| "step C (St Z Q (F d L e (Both a b)#gs))=[St Z Q (F d L e a#F d L e b#gs)]"
| "step C (St Z Q (F d L e (Either a b)#gs))=[St Z Q (F d L e a#gs),St Z Q (F d L e b#gs)]"
| "step C (St Z Q (F d L e (AllG A a)#gs))=[St Z Q (F d (A#L) (Eigen (length L)#e) a#gs)]"
| "step C (St Z Q (F d L e (ExG A a)#gs))=[St (extend Z L [A]) Q (F d L (alloc Z L [A] e) a#gs)]"
| "step C (St Z Q (F d L e (Local p X h b a)#gs))=[St Z Q (F (Cl p X h b e#d) L e a#gs)]"
| "step C (St Z Q (F d L e (Call p t)#gs))=
    concat (map (fire C d L (atL L e t) Z Q gs) (filter (\<lambda>c. predOf c=p) d))"
| "step C (St Z Q (F d L e (Dyn t)#gs))=
    concat (map (fire C d L (atL L e t) Z Q gs) d)"

lemma choices:
 "v\<in>set (concat (map f ds)) \<longleftrightarrow> (\<exists>p X h b z. Cl p X h b z\<in>set ds \<and> v\<in>set (f (Cl p X h b z)))"
 by (auto; metis closure.exhaust)
lemma call_move:
 "Cl p X h b z\<in>set d \<Longrightarrow> v\<in>set (fire C d L (atL L e a) Z Q gs (Cl p X h b z)) \<Longrightarrow>
  target g p a \<Longrightarrow> move C (St Z Q (F d L e g#gs)) v"
 by (auto simp:Let_def consistent split:if_splits intro:move.resolve)
lemma step_sound: "v\<in>set (step C s) \<Longrightarrow> move C s v"
 apply (induction C s rule:step.induct)
 prefer 10
 subgoal by (simp only:step.simps choices,elim exE conjE,erule call_move,assumption,simp)
 prefer 9
 subgoal by (simp only:step.simps choices set_filter mem_Collect_eq predOf.simps,elim exE conjE,erule call_move,assumption,simp)
 by (auto simp:Let_def consistent split:if_splits intro:move.intros)
lemma step_complete: "move C s v \<Longrightarrow> v\<in>set (step C s)"
proof (induction rule:move.induct)
 case (resolve g p a X h b z d Z L e Q gs)
 then show ?case
  by (cases g; simp only:target.simps step.simps choices; (elim conjE)?; (erule FalseE)?)
    (rule exI[of _ p],rule exI[of _ X],rule exI[of _ h],rule exI[of _ b],rule exI[of _ z],simp add:Let_def consistent)+
qed (auto simp:Let_def consistent)
end
