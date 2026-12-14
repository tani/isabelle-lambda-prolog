theory Diagnostics imports Machine begin

text \<open>A rejection is local to one branch. Pattern violations carry the actual
  equation after propagation and raising, including the local type context.\<close>
datatype fault = LogicalFailure | IllTyped | PatternError types equation | DepthExceeded
datatype 'a outcome = Success 'a | Rejected fault
fun relabel where
 "relabel f (Success x)=Success (f x)"
| "relabel f (Rejected r)=Rejected r"
fun keep where "keep (Success x)=[x]" | "keep (Rejected r)=[]"
definition successes where "successes xs=concat (map keep xs)"

definition firstBad where
 "firstBad C Z Q=List.find (\<lambda>q. \<not> patterned C Z (eraseEq q)) Q"
definition diagnose where
 "diagnose C Z Q=(case backend C Z Q of
   TypeError \<Rightarrow> Rejected IllTyped
 | NonPattern \<Rightarrow> (case firstBad C Z Q of Some q \<Rightarrow> Rejected (PatternError Z q)
                  | None \<Rightarrow> Rejected IllTyped)
 | NoSolution \<Rightarrow> Rejected LogicalFailure
 | YesMGU r \<Rightarrow> Success r)"

lemma bad_none:
 "firstBad C Z Q=None \<longleftrightarrow> list_all (patterned C Z) (map eraseEq Q)"
 unfolding firstBad_def by (induction Q) auto
lemma bad_some:
 "firstBad C Z Q=Some q \<Longrightarrow> q\<in>set Q \<and> \<not> patterned C Z (eraseEq q)"
 unfolding firstBad_def by (induction Q) (auto split:if_splits)
lemma rejection_iff:
 "backend C Z Q=NonPattern \<longleftrightarrow>
   list_all (correctEq (world C Z)) Q \<and> \<not>fragment C Z Q"
 unfolding backend_def verify_all
 by (auto simp:pattern_guard split:option.splits if_splits)
lemma located:
 "diagnose C Z Q=Rejected (PatternError W q) \<longleftrightarrow>
    W=Z \<and> backend C Z Q=NonPattern \<and> firstBad C Z Q=Some q"
 by (auto simp:diagnose_def split:verdict.splits option.splits)
theorem pattern_error_sound:
 assumes d:"diagnose C Z Q=Rejected (PatternError W q)"
 shows "W=Z \<and> q\<in>set Q \<and> correctEq (world C Z) q \<and>
        \<not>(\<exists>e. presents meta C (doms Z) (results Z) (eraseEq q) e)"
proof -
 have h:"W=Z" "list_all (correctEq (world C Z)) Q" "firstBad C Z Q=Some q"
   using d unfolding located rejection_iff by blast+
 have t:"correctEq (world C Z) q" using h(2) bad_some[OF h(3)] by (auto simp:list_all_iff)
 show ?thesis using one_pattern[OF t] bad_some[OF h(3)] h t by blast
qed
theorem pattern_error_exact:
 "(\<exists>q. diagnose C Z Q=Rejected (PatternError Z q)) \<longleftrightarrow>
    list_all (correctEq (world C Z)) Q \<and> \<not>fragment C Z Q"
 unfolding located rejection_iff by (cases "firstBad C Z Q") (auto simp:bad_none pattern_guard)
lemma diagnose_success:
 "diagnose C Z Q=Success r \<longleftrightarrow> backend C Z Q=YesMGU r"
 by (auto simp:diagnose_def split:verdict.splits option.splits)

text \<open>Both equality and backchaining propose a constraint before deciding
  whether the continuation is reachable. All other steps are unconditional.\<close>
datatype 'a proposal = Ready 'a | CheckPool types pool 'a
fun convertP where
 "convertP f (Ready a)=Ready (f a)"
| "convertP f (CheckPool Z Q a)=CheckPool Z Q (f a)"
fun decide where
 "decide C (Ready a)=Success a"
| "decide C (CheckPool Z Q a)=relabel (\<lambda>_. a) (diagnose C Z Q)"
lemma keep_decide[simp]:
 "keep (decide C (CheckPool Z Q a))=(if acceptsV (backend C Z Q) then [a] else [])"
 by (auto simp:diagnose_def split:verdict.splits option.splits)
lemma decide_convert:
 "decide C (convertP f a)=relabel f (decide C a)"
 by (cases a) (auto simp:diagnose_def split:verdict.splits option.splits)

fun tryClause where
 "tryClause C d L a Z Q gs (Cl p X h b z)=
   (let W=extend Z L X; f=alloc Z L X z; R=constrain C W Q L propT a (atL L f h)
    in CheckPool W R (St W R (F d L f b#gs)))"
fun propose :: "env \<Rightarrow> state \<Rightarrow> state proposal list" where
 "propose C (St Z Q (F d L e (Eq T a b)#gs))=
    (let R=constrain C Z Q L T (atL L e a) (atL L e b) in [CheckPool Z R (St Z R gs)])"
| "propose C (St Z Q (F d L e (Call p t)#gs))=
    map (tryClause C d L (atL L e t) Z Q gs) (filter (\<lambda>c. predOf c=p) d)"
| "propose C (St Z Q (F d L e (Dyn t)#gs))=
    map (tryClause C d L (atL L e t) Z Q gs) d"
| "propose C s=map Ready (step C s)"

fun tryBlock where
 "tryBlock C d L a Z Q gs (Allocate X h b z)=
   (let W=extend Z L X; f=alloc Z L X z; R=constrain C W Q L propT a (arg L f h)
    in CheckPool W R (St W R (F d L f b#gs)))"
fun proposeVM :: "env \<Rightarrow> vm \<Rightarrow> vm proposal list" where
 "proposeVM C (St Z Q (F d L e (Unify T a b)#gs))=
    (let R=constrain C Z Q L T (arg L e a) (arg L e b) in [CheckPool Z R (St Z R gs)])"
| "proposeVM C (St Z Q (F d L e (Execute p t)#gs))=
    map (tryBlock C d L (arg L e t) Z Q gs) (lookupT (fst d) (path p))"
| "proposeVM C (St Z Q (F d L e (MetaCall t)#gs))=
    map (tryBlock C d L (arg L e t) Z Q gs) (snd d)"
| "proposeVM C s=map Ready (tick C s)"

lemma try_correct:
 "keep (decide C (tryClause C d L t Z Q gs c))=fire C d L t Z Q gs c"
 by (cases c) (simp add:Let_def del:decide.simps)
lemma proposed_step:
 "successes (map (decide C) (propose C s))=step C s"
 by (induction C s rule:step.induct)
    (simp_all add:successes_def Let_def comp_def try_correct del:decide.simps(2))
lemma block_correct:
 "tryBlock C (link d) L t Z Q (map encF gs) (assemble c)=
    convertP enc (tryClause C d L t Z Q gs c)"
 by (cases c) (simp add:Let_def)
lemma proposed_lockstep:
 "proposeVM C (enc c)=map (convertP enc) (propose C c)"
 by (induction C c rule:step.induct)
    (simp_all add:Let_def block_correct comp_def)
definition attempts where "attempts C s=map (decide C) (propose C s)"
definition attemptsVM where "attemptsVM C v=map (decide C) (proposeVM C v)"
theorem diagnostic_lockstep:
 "attemptsVM C (enc c)=map (relabel enc) (attempts C c)"
 by (simp add:attemptsVM_def attempts_def proposed_lockstep comp_def decide_convert)
lemma relabel_rejected[simp]: "relabel f x=Rejected r \<longleftrightarrow> x=Rejected r"
 by (cases x) auto
lemma rejected_at:
 "Rejected (PatternError Z q)\<in>set (attempts C c) \<longleftrightarrow>
  (\<exists>Q v. CheckPool Z Q v\<in>set (propose C c) \<and> diagnose C Z Q=Rejected (PatternError Z q))"
proof
 assume h:"Rejected (PatternError Z q)\<in>set (attempts C c)"
 obtain p where a:"p\<in>set (propose C c)" "decide C p=Rejected (PatternError Z q)" using h unfolding attempts_def by auto
 show "\<exists>Q v. CheckPool Z Q v\<in>set (propose C c) \<and> diagnose C Z Q=Rejected (PatternError Z q)"
 proof (cases p)
  case (Ready x) then show ?thesis using a by simp
 next
  case (CheckPool W R v)
  have b:"diagnose C W R=Rejected (PatternError Z q)" using a CheckPool by simp
  have "Z=W" using b unfolding located by simp
  then show ?thesis using a(1) CheckPool b by blast
 qed
next
 assume "\<exists>Q v. CheckPool Z Q v\<in>set (propose C c) \<and> diagnose C Z Q=Rejected (PatternError Z q)"
 then obtain Q v where m:"CheckPool Z Q v\<in>set (propose C c)" "diagnose C Z Q=Rejected (PatternError Z q)" by blast
 show "Rejected (PatternError Z q)\<in>set (attempts C c)" using imageI[OF m(1),of "decide C"] by (simp add:attempts_def m)
qed

end
