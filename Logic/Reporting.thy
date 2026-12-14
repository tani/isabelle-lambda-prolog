theory Reporting imports Diagnostics begin
type_synonym report = "answer outcome"
type_synonym ('d,'g) explore = "env \<Rightarrow> ('d,'g) config \<Rightarrow> ('d,'g) config outcome list"

definition terminal :: "env \<Rightarrow> types \<Rightarrow> pool \<Rightarrow> report" where
 "terminal C Z Q=relabel (\<lambda>r. (Z,Q,r)) (diagnose C Z Q)"
lemma kept_terminal[simp]: "keep (terminal C Z Q)=finish C Z Q"
 by (simp add:terminal_def diagnose_def finish_def split:verdict.splits option.splits)
fun alternatives where
 "alternatives []=[Rejected LogicalFailure]"
| "alternatives (x#xs)=x#xs"
lemma kept_alternatives[simp]: "successes (alternatives xs)=successes xs"
 by (cases xs) (simp_all add:successes_def)
lemma alternatives_map[simp]:
 "alternatives (map (relabel f) xs)=map (relabel f) (alternatives xs)"
 by (cases xs) auto
text \<open>A rejected attempt has already consumed its parent's step.
  Even at depth zero, preserve that diagnostic instead of a cutoff.\<close>
fun scan :: "('d,'g) explore \<Rightarrow> env \<Rightarrow> nat \<Rightarrow> ('d,'g) config outcome \<Rightarrow> report list" where
 "scan f C n (Rejected r)=[Rejected r]"
| "scan f C 0 (Success s)=[Rejected DepthExceeded]"
| "scan f C (Suc n) (Success (St Z Q gs))=
   (if gs=[] then [terminal C Z Q]
    else concat (map (scan f C n) (alternatives (f C (St Z Q gs)))))"

lemma successes_Cons[simp]: "successes (x#xs)=keep x @ successes xs"
 by (simp add:successes_def)
lemma successes_Nil[simp]: "successes []=[]" by (simp add:successes_def)
lemma successes_append[simp]: "successes (xs@ys)=successes xs @ successes ys"
 by (simp add:successes_def)
lemma keep_children:
 assumes h:"\<And>s. successes (scan attempts C n (Success s))=naive n C s"
 shows "successes (concat (map (scan attempts C n) xs)) =
         concat (map (naive n C) (successes xs))"
proof (induction xs)
 case Nil then show ?case by simp
next
 case (Cons x xs)
 show ?case by (cases x) (simp_all add:h Cons.IH)
qed
theorem scan_conservative:
 "successes (scan attempts C n (Success s))=naive n C s"
proof (induction n arbitrary:s)
 case 0 then show ?case by simp
next
 case (Suc n)
 have h:"\<And>t. successes (attempts C t)=step C t" unfolding attempts_def by (rule proposed_step)
 show ?case by (cases s) (simp add:keep_children[OF Suc.IH] h split:if_splits)
qed
lemma scan_lockstep:
 "scan attemptsVM C n (relabel enc x)=scan attempts C n x"
proof (induction n arbitrary:x)
 case 0 then show ?case by (cases x) simp_all
next
 case (Suc n)
 have h:"\<And>Z Q gs. attemptsVM C (St Z Q (map encF gs))=
      map (relabel enc) (attempts C (St Z Q gs))"
    by (rule diagnostic_lockstep[of C "St _ _ _",simplified])
 show ?case
 proof (cases x)
  case (Success v) then show ?thesis by (cases v) (simp add:h comp_def Suc.IH)
 next
  case (Rejected r) then show ?thesis by simp
 qed
qed

type_synonym agenda = "(nat \<times> vm outcome) list"
fun cost :: "env \<Rightarrow> nat \<Rightarrow> vm outcome \<Rightarrow> nat" where
 "cost C n (Rejected r)=1"
| "cost C 0 (Success v)=1"
| "cost C (Suc n) (Success v)=Suc (sum_list (map (cost C n) (alternatives (attemptsVM C v))))"
definition remaining where
 "remaining C (cs::agenda)=sum_list (map (\<lambda>(n,x). cost C n x) cs)"
function runStack :: "env \<Rightarrow> agenda \<Rightarrow> report list \<Rightarrow> report list" where
 "runStack C [] acc=rev acc"
| "runStack C ((n,Rejected r)#cs) acc=runStack C cs (Rejected r#acc)"
| "runStack C ((0,Success v)#cs) acc=runStack C cs (Rejected DepthExceeded#acc)"
| "runStack C ((Suc n,Success (St Z Q []))#cs) acc=runStack C cs (terminal C Z Q#acc)"
| "runStack C ((Suc n,Success (St Z Q (g#gs)))#cs) acc=
   runStack C (map (Pair n) (alternatives (attemptsVM C (St Z Q (g#gs)))) @ cs) acc"
 by pat_completeness auto
termination
 by (relation "measure (\<lambda>(C,cs,acc). remaining C cs)") (auto simp:remaining_def comp_def)
lemma stack_scan:
 "runStack C cs acc=rev acc @ concat (map (\<lambda>(n,x). scan attemptsVM C n x) cs)"
 by (induction C cs acc rule:runStack.induct) (simp_all add:comp_def)

definition reportNaive where
 "reportNaive n C P X g=(if typecheck C P X g then scan attempts C n (Success (initial P X g))
    else [Rejected IllTyped])"
definition reportWam where
 "reportWam n C P X g=(if typecheck C P X g then
    runStack C [(n,Success (boot (link (map closeRule P)) X g))] []
    else [Rejected IllTyped])"
theorem identical_reports: "reportWam n C P X g=reportNaive n C P X g"
proof -
 have h:"scan attemptsVM C n (Success (boot (link (map closeRule P)) X g))=
         scan attempts C n (Success (initial P X g))"
    using scan_lockstep[of C n "Success (initial P X g)"] by (simp add:initial_def boot_def)
 show ?thesis by (simp add:reportWam_def reportNaive_def stack_scan h)
qed
theorem answers_preserved:
 "successes (reportNaive n C P X g)=executeNaive n C P X g"
 "successes (reportWam n C P X g)=executeWam n C P X g"
 by (simp_all add:identical_reports identical reportNaive_def executeNaive_def scan_conservative)

lemma scan_code[code]:
 "scan f C n (Rejected r)=[Rejected r]"
 "scan f C n (Success (St Z Q gs))=
   (if n=0 then [Rejected DepthExceeded] else if gs=[] then [terminal C Z Q]
    else concat (map (scan f C (n-1)) (alternatives (f C (St Z Q gs)))))"
 by (cases n;simp)+
lemma stack_code[code]:
 "runStack C [] acc=rev acc"
 "runStack C ((n,Rejected r)#cs) acc=runStack C cs (Rejected r#acc)"
 "runStack C ((n,Success (St Z Q gs))#cs) acc=
   (if n=0 then runStack C cs (Rejected DepthExceeded#acc)
    else if gs=[] then runStack C cs (terminal C Z Q#acc)
    else runStack C (map (Pair (n-1)) (alternatives (attemptsVM C (St Z Q gs)))@cs) acc)"
 by (cases n;cases gs;simp)+

text \<open>Reachability of a test uses the operational relation, independently
  of the diagnostic traversal. A failing test need not have a successor.\<close>
fun tested :: "nat \<Rightarrow> env \<Rightarrow> state \<Rightarrow> types \<Rightarrow> pool \<Rightarrow> bool" where
 "tested 0 C s Z Q=False"
| "tested (Suc n) C (St W R gs) Z Q=
   (if gs=[] then W=Z \<and> R=Q else
    (\<exists>v. CheckPool Z Q v\<in>set (propose C (St W R gs))) \<or>
    (\<exists>v. move C (St W R gs) v \<and> tested n C v Z Q))"

lemma can_continue:
 "Success v\<in>set (attempts C s) \<longleftrightarrow> move C s v"
proof -
 have a:"\<And>xs. v\<in>set (successes xs) \<longleftrightarrow> Success v\<in>set xs"
 proof -
  fix xs show "v\<in>set (successes xs) \<longleftrightarrow> Success v\<in>set xs"
   by (induction xs) (simp,rename_tac x xs,case_tac x,auto)
 qed
 show ?thesis
   unfolding a[symmetric] attempts_def proposed_step by (blast intro:step_sound step_complete)
qed

lemma in_children:
 "Rejected (PatternError Z q)\<in>set (concat (map (scan attempts C n) xs)) \<longleftrightarrow>
  Rejected (PatternError Z q)\<in>set xs \<or>
  (\<exists>v. Success v\<in>set xs \<and> Rejected (PatternError Z q)\<in>set (scan attempts C n (Success v)))"
proof (induction xs)
 case Nil then show ?case by simp
next
 case (Cons x xs)
 show ?case by (cases x; simp add:Cons.IH del:set_concat; blast)
qed

lemma in_alternatives:
 "Rejected (PatternError Z q)\<in>set (concat (map (scan attempts C n) (alternatives (attempts C s)))) \<longleftrightarrow>
  (\<exists>Q v. CheckPool Z Q v\<in>set (propose C s) \<and> diagnose C Z Q=Rejected (PatternError Z q)) \<or>
  (\<exists>v. move C s v \<and> Rejected (PatternError Z q)\<in>set (scan attempts C n (Success v)))"
 unfolding in_children rejected_at[symmetric] can_continue[symmetric]
 by (cases "attempts C s") auto
lemma scan_error:
 "Rejected (PatternError Z q)\<in>set (scan attempts C n (Success s)) \<longleftrightarrow>
   (\<exists>Q. tested n C s Z Q \<and> diagnose C Z Q=Rejected (PatternError Z q))"
proof (induction n arbitrary:s)
 case 0 then show ?case by simp
next
 case (Suc n)
 obtain W R gs where st:"s=St W R gs" by (cases s) auto
 show ?case
 proof (cases "gs=[]")
  case True
  have rev:"\<And>f x r. Rejected r=relabel f x \<longleftrightarrow> x=Rejected r" by (metis relabel_rejected)
  show ?thesis by (auto simp:st True terminal_def rev located)
 next
  case False
  show ?thesis by (simp only:st scan.simps tested.simps False if_False in_alternatives Suc.IH; blast)
 qed
qed

definition encountered where
 "encountered n C P X g Z Q \<longleftrightarrow> wellTyped C P X g \<and> tested n C (initial P X g) Z Q"
lemma output_error:
 "Rejected (PatternError Z q)\<in>set (reportNaive n C P X g) \<longleftrightarrow>
  (\<exists>Q. encountered n C P X g Z Q \<and> diagnose C Z Q=Rejected (PatternError Z q))"
 unfolding reportNaive_def typecheck_iff encountered_def
 by (cases "wellTyped C P X g"; simp add:scan_error)
theorem reported_exact:
 "(\<exists>q. Rejected (PatternError Z q)\<in>set (reportNaive n C P X g)) \<longleftrightarrow>
  (\<exists>Q. encountered n C P X g Z Q \<and> list_all (correctEq (world C Z)) Q \<and> \<not>fragment C Z Q)"
 unfolding output_error pattern_error_exact[symmetric] by blast
theorem reported_sound:
 "Rejected (PatternError Z q)\<in>set (reportNaive n C P X g) \<Longrightarrow>
   (\<exists>Q. encountered n C P X g Z Q \<and> q\<in>set Q) \<and> correctEq (world C Z) q \<and>
   \<not>(\<exists>e. presents meta C (doms Z) (results Z) (eraseEq q) e)"
 unfolding output_error by (blast dest:pattern_error_sound)

end
