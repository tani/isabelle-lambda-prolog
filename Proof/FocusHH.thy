theory FocusHH imports Uniformization begin

context signatureHH
begin

text \<open>Goal reduction and backchaining on a single selected clause.
Each selection gets its own list of instantiations. The program is
unchanged throughout backchaining.\<close>
inductive reduceF :: "qt set => qt => bool" and selectF :: "qt set => qt => qt => bool" where
 doneF: "reduceF P (symb 2)"
| bothF: "reduceF P a ==> reduceF P b ==> reduceF P (conjF a b)"
| leftF: "reduceF P a ==> reduceF P (disjF a b)"
| rightF: "reduceF P b ==> reduceF P (disjF a b)"
| localF: "reduceF (insert a P) b ==> reduceF P (impF a b)"
| eigenF: "(!!n. k<=n ==> reduceF P (b \<bullet> eig i n)) ==> reduceF P (allF i b)"
| witnessF: "useTerm True i t ==> reduceF P (b \<bullet> t) ==> reduceF P (exF i b)"
| callF: "atomicF a ==> d:P ==> selectF P d a ==> reduceF P a"
| hitF: "selectF P a a"
| fstF: "selectF P a g ==> selectF P (conjF a b) g"
| sndF: "selectF P b g ==> selectF P (conjF a b) g"
| ruleF: "reduceF P a ==> selectF P b g ==> selectF P (impF a b) g"
| instF: "useTerm True i t ==> selectF P (b \<bullet> t) g ==> selectF P (allF i b) g"

lemma unfocus:
 "reduceF P a ==> U P a"
 "selectF P d g ==> ALL Q. P <= Q --> d:Q --> atomicF g --> U Q g"
proof (induction rule:reduceF_selectF.inducts)
 case eigenF then show ?case by (meson seq.ar)
next
 case callF then show ?case by blast
next
 case fstF then show ?case by (meson seq.cl subset_insertI subset_trans insertCI)
next
 case sndF then show ?case by (meson seq.cl subset_insertI subset_trans insertCI)
next
 case ruleF then show ?case by (meson seq.il weakenU subset_insertI subset_trans insertCI)
next
 case instF then show ?case by (meson seq.al subset_insertI subset_trans insertCI)
qed (auto intro:seq.ax seq.tt seq.cr seq.dl seq.dr seq.ir seq.er)

definition coversF where
 "coversF P Q = (ALL d:P. ALL R g. Q <= R --> atomicF g --> selectF R d g --> reduceF R g)"
lemma extendF: "coversF P Q ==> coversF (insert d P) (insert d Q)"
 unfolding coversF_def by (blast intro:callF)
lemma laterF: "coversF P Q ==> Q <= R ==> coversF P R"
 unfolding coversF_def by blast
lemma focus:
 "U P g ==> coversF P Q ==> reduceF Q g"
proof (induction arbitrary:Q rule:seq.induct)
 case ax then show ?case unfolding coversF_def by (blast intro:hitF)
next
 case ir then show ?case by (blast intro:localF extendF)
next
 case (ar k P b i) show ?case by (rule eigenF[where k=k], use ar in blast)
next
 case cl
 show ?case by (rule cl.IH, use cl.hyps cl.prems in \<open>unfold coversF_def, blast intro:fstF sndF\<close>)
next
 case (il g a b P)
 show ?case
 proof (rule il.IH(2))
  show "coversF (insert b P) Q" using il.hyps il.prems il.IH(1)[OF laterF[OF il.prems]]
    unfolding coversF_def by (blast intro:ruleF)
 qed
next
 case al
 show ?case by (rule al.IH, use al.hyps al.prems in \<open>unfold coversF_def, blast intro:instF\<close>)
qed (auto intro:doneF bothF leftF rightF witnessF)
theorem focused_U: "U P a = reduceF P a"
 by (intro iffI, rule focus, assumption, unfold coversF_def, blast intro:callF, rule unfocus(1), assumption)
theorem focused_LJ:
 "finite P ==> (!!a. a:P ==> EX d. D4 d & d []=a) ==> G4 g ==> LJ P (g []) = reduceF P (g [])"
 by (simp only:hohh_uniformization focused_U)

text \<open>Separate clause instantiation from solving the premises.\<close>
inductive opensF :: "qt => qt => qt list => bool" where
 factO: "opensF a a []"
| fstO: "opensF a g bs ==> opensF (conjF a b) g bs"
| sndO: "opensF b g bs ==> opensF (conjF a b) g bs"
| bodyO: "opensF b g bs ==> opensF (impF a b) g (a#bs)"
| instO: "useTerm True i t ==> opensF (b \<bullet> t) g bs ==> opensF (allF i b) g bs"

lemma closeF:
 "opensF d a bs ==> (!!b. b:set bs ==> reduceF P b) ==> selectF P d a"
 by (induction rule:opensF.induct) (auto intro:hitF fstF sndF ruleF instF)
lemma hhreduction [consumes 1, case_names endS bothS leftS rightS localS eigenS witS atomS]:
 assumes h:"reduceF P a"
 and t:"!!P. R P (symb 2)"
 and c:"!!P a b. R P a ==> R P b ==> R P (conjF a b)"
 and l:"!!P a b. R P a ==> R P (disjF a b)"
 and r:"!!P a b. R P b ==> R P (disjF a b)"
 and i:"!!P a b. R (insert a P) b ==> R P (impF a b)"
 and u:"!!k P b i. (!!n. k<=n ==> R P (b \<bullet> eig i n)) ==> R P (allF i b)"
 and e:"!!i t P b. useTerm True i t ==> R P (b \<bullet> t) ==> R P (exF i b)"
 and m:"!!a d P bs. atomicF a ==> d:P ==> opensF d a bs ==> (!!b. b:set bs ==> R P b) ==> R P a"
 shows "R P a"
proof -
 have "reduceF P a ==> R P a"
  "selectF P d a ==> EX bs. opensF d a bs & (ALL b:set bs. R P b)" for P d a
 proof (induction rule:reduceF_selectF.inducts)
  case callF then show ?case by (blast intro:m)
 next
  case (ruleF P a b g)
  then obtain bs where h:"opensF b g bs" "ALL c:set bs. R P c" by blast
  show ?case by (rule exI[of _ "a#bs"],use ruleF h bodyO[OF h(1),of a] in auto)
 next
  case doneF show ?case by (rule t)
 next
  case bothF then show ?case by (blast intro:c)
 next
  case leftF then show ?case by (blast intro:l)
 next
  case rightF then show ?case by (blast intro:r)
 next
  case localF then show ?case by (blast intro:i)
 next
  case (eigenF k P b i) show ?case by (rule_tac k=k in u, use eigenF in blast)
 next
  case witnessF then show ?case by (blast intro:e)
 next
  case hitF show ?case by (rule exI[of _ "[]"],simp add:factO)
 next
  case fstF then show ?case by (blast intro:fstO)
 next
  case sndF then show ?case by (blast intro:sndO)
 next
  case instF then show ?case by (blast intro:instO)
 qed
 then show ?thesis using h by blast
qed

ML \<open>
val _ = if null (Thm_Deps.all_oracles @{thms focused_U focused_LJ hhreduction closeF})
 then writeln "Focused clauses: no oracle dependencies" else error "Unexpected oracle dependency"
\<close>
end
end
