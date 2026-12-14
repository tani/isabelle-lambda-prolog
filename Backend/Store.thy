theory Store imports Guard begin

fun domains :: "ty \<Rightarrow> types" where
 "domains (Atom k)=[]" | "domains (Arr A B)=domains B@[A]"
fun codomain :: "ty \<Rightarrow> nat" where
 "codomain (Atom k)=k" | "codomain (Arr A B)=codomain B"
lemma tele_append: "telescope (L@M) T=telescope M (telescope L T)"
 by (induction L arbitrary:T) auto
lemma decompose: "telescope (domains A) (Atom (codomain A))=A"
 by (induction A rule:LambdaType.type.induct) (auto simp:tele_append)
definition entry :: "types \<Rightarrow> env" where "entry Z i=(if i<length Z then Z!i else propT)"
definition doms where "doms Z x=domains (entry Z x)"
definition results where "results Z x=codomain (entry Z x)"
definition world where "world C Z=pick C (entry Z)"
lemma world_eq: "world C Z=sig meta C (doms Z) (results Z)"
 by (simp add:world_def pick_fill sig_def doms_def results_def decompose)

type_synonym equation = "types \<times> ty \<times> expr \<times> expr"
type_synonym pool = "equation list"
fun eraseEq :: "equation \<Rightarrow> rawEq" where
 "eraseEq (L,T,a,b)=(L,T,eraseT (length L) a,eraseT (length L) b)"
fun correctEq where
 "correctEq G (L,T,a,b)=(typesOf G [] L a T \<and> typesOf G [] L b T)"
fun verifyEq where
 "verifyEq G (L,T,a,b)=(infer G [] L a=Some T \<and> infer G [] L b=Some T)"
lemma verifyEq_ok: "verifyEq G q=correctEq G q" by (cases q) (simp add:infer_iff)
fun patterned where
 "patterned C Z (L,T,a,b)=(accepts C (doms Z) (results Z) L T a \<and> accepts C (doms Z) (results Z) L T b)"
abbreviation fragment where "fragment C Z Q \<equiv> Miller meta C (doms Z) (results Z) (map eraseEq Q)"
lemma one_pattern:
 "correctEq (world C Z) q \<Longrightarrow>
  patterned C Z (eraseEq q) \<longleftrightarrow> (\<exists>e. presents meta C (doms Z) (results Z) (eraseEq q) e)"
proof -
 obtain L T a b where q:"q=(L,T,a,b)" by (cases q) auto
 assume "correctEq (world C Z) q"
 then have a:"ctx L (sig meta C (doms Z) (results Z)) \<turnstile> eraseT (length L) a : T"
    and b:"ctx L (sig meta C (doms Z) (results Z)) \<turnstile> eraseT (length L) b : T"
   unfolding world_eq q correctEq.simps by (blast intro:checked_term)+
 show ?thesis unfolding q eraseEq.simps patterned.simps accepts_iff[OF a] accepts_iff[OF b]
   apply (intro iffI)
    apply (elim conjE exE)
    subgoal for c d by (rule exI[of _ "(L,T,c,d)"]) simp
   apply (elim exE)
   subgoal for e by (cases e) auto
   done
qed
lemma pattern_guard:
 "list_all (correctEq (world C Z)) Q \<Longrightarrow>
  list_all (patterned C Z) (map eraseEq Q) \<longleftrightarrow> fragment C Z Q"
 unfolding Miller_def presentation_def
proof (induction Q)
 case Nil then show ?case by (simp add:meta_inj)
next
 case (Cons q Q)
 have decomp:"\<And>P x xs. (\<exists>ys. list_all2 P (x#xs) ys) \<longleftrightarrow> (\<exists>y. P x y) \<and> (\<exists>zs. list_all2 P xs zs)"
   by (auto simp:list_all2_Cons1)
 show ?case using Cons by (simp add:decomp meta_inj one_pattern)
qed
definition viable where
 "viable C Z Q \<longleftrightarrow> list_all (correctEq (world C Z)) Q \<and> fragment C Z Q \<and>
  solvable meta C (doms Z) (results Z) (map eraseEq Q)"
type_synonym principal = "tel \<times> sub"
datatype verdict = TypeError | NonPattern | NoSolution | YesMGU principal
definition backend where
 "backend C Z Q=
   (if \<not> list_all (verifyEq (world C Z)) Q then TypeError
    else if \<not> list_all (patterned C Z) (map eraseEq Q) then NonPattern
    else case runTyped C (doms Z) (results Z) (map eraseEq Q) of
      None \<Rightarrow> NoSolution | Some r \<Rightarrow> YesMGU r)"
lemma verify_all:
 "list_all (verifyEq G) Q = list_all (correctEq G) Q"
 by (simp add:list_all_iff verifyEq_ok)
lemma backend_ok:
 "backend C Z Q=YesMGU (K,m) \<Longrightarrow> viable C Z Q \<and>
  rawMGU meta C (doms Z) (results Z) (map eraseEq Q) K m"
proof -
 assume b:"backend C Z Q=YesMGU (K,m)"
 have t:"list_all (correctEq (world C Z)) Q" and p:"list_all (patterned C Z) (map eraseEq Q)"
   and r:"runTyped C (doms Z) (results Z) (map eraseEq Q)=Some (K,m)"
   using b by (auto simp:backend_def verify_all split:if_splits option.splits)
 have a:"fragment C Z Q" using pattern_guard[OF t] p by blast
 show ?thesis using t a runTyped_principal[OF a r] runTyped_complete[OF a] r by (auto simp:viable_def)
qed
lemma backend_complete:
 "viable C Z Q \<Longrightarrow> \<exists>r. backend C Z Q=YesMGU r"
 unfolding viable_def backend_def verify_all
 by (cases "runTyped C (doms Z) (results Z) (map eraseEq Q)") (auto simp:pattern_guard dest:runTyped_complete)
fun acceptsV where "acceptsV (YesMGU r)=True" | "acceptsV _=False"
theorem consistent: "acceptsV (backend C Z Q) \<longleftrightarrow> viable C Z Q"
 by (cases "backend C Z Q") (auto dest:backend_ok backend_complete)
end
