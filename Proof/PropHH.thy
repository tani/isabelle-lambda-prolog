theory PropHH imports Uniformization begin

section \<open>Propositional programs and derivability\<close>

text \<open>A pair (p,b) denotes b implies p. Bodies can themselves
contain hypothetical goals. Recursion and nesting are unrestricted.\<close>
datatype pg = PT | PA nat | PC pg pg | PO pg pg | PI nat pg pg
type_synonym pdb = "(nat * pg) set"

inductive derives :: "pdb => pg => bool" where
 pt: "derives W PT"
| pc: "derives W a ==> derives W b ==> derives W (PC a b)"
| pl: "derives W a ==> derives W (PO a b)"
| pr: "derives W b ==> derives W (PO a b)"
| pi: "derives (insert (p,b) W) a ==> derives W (PI p b a)"
| pa: "(p,b):W ==> derives W b ==> derives W (PA p)"

lemma grow: "derives W g ==> W <= V ==> derives V g"
proof (induction arbitrary:V rule:derives.induct)
 case (pa p b W) show ?case by (rule derives.pa[OF subsetD[OF pa.prems pa.hyps(1)] pa.IH[OF pa.prems]])
next
 case pi show ?case by (rule derives.pi[OF pi.IH[OF insert_mono[OF pi.prems]]])
qed (blast intro:derives.pt derives.pc derives.pl derives.pr)+

section \<open>Translation to sequents\<close>

abbreviation predP where "predP p == eig 0 p"
fun formP where
 "formP PT=symb 2"
| "formP (PA p)=predP p"
| "formP (PC a b)=conjF (formP a) (formP b)"
| "formP (PO a b)=disjF (formP a) (formP b)"
| "formP (PI p b g)=impF (impF (formP b) (predP p)) (formP g)"
fun ruleP where "ruleP (p,b)=impF (formP b) (predP p)"

text \<open>Left implication can extend a sequent with an atom. Each
such atom must already be derivable in the current program. Weakening
preserves this invariant when a hypothetical goal adds a rule.\<close>
definition goodP where
 "goodP W P = (ALL x:P. x : ruleP ` W | (EX p. x=predP p & derives W (PA p)))"
lemma good_local:
 "goodP W P ==> goodP (insert (p,b) W) (insert (ruleP (p,b)) P)"
 unfolding goodP_def image_insert using grow[OF _ subset_insertI[of W "(p,b)"]] by blast
lemma good_left:
 "goodP W P ==> impF a b:P ==> EX p g. (p,g):W & a=formP g & b=predP p"
 unfolding goodP_def by (drule bspec,assumption,auto)
lemma good_ax:
 "goodP W P ==> a:P ==> atomicF a ==> a=formP g ==> derives W g"
 unfolding goodP_def apply (drule bspec,assumption) by (cases g; auto)
lemma good_no:
 "goodP W P ==> conjF a b:P ==> False"
 "goodP W P ==> allF i c:P ==> False"
 unfolding goodP_def by (drule bspec,assumption,auto)+

context signatureHH begin
lemma reflectP:
 "U P f ==> goodP W P ==> f=formP g ==> derives W g"
proof (induction arbitrary:W g rule:seq.induct)
 case ax then show ?case by (blast intro:good_ax)
next
 case (il x a b P)
 obtain p h where e:"(p,h):W" "a=formP h" "b=predP p"
  using good_left[OF il.prems(1) il.hyps(2)] by blast
 have d:"derives W (PA p)" by (rule derives.pa[OF e(1)],rule il.IH(1)[OF il.prems(1) e(2)])
 have "goodP W (insert b P)" using il.prems(1) d e(3) unfolding goodP_def by blast
 then show ?case by (rule il.IH(2)[OF _ il.prems(2)])
next
 case (ir a P b)
 show ?case
 proof (cases g)
  case (PI p h q)
  have m:"goodP (insert (p,h) W) (insert (impF (formP h) (predP p)) P)"
   using good_local[OF ir.prems(1),of p h] by simp
  show ?thesis using PI ir.prems(2) ir.IH m by (auto intro:derives.pi)
 qed (use ir.prems in auto)
next
 case tt have "g=PT" using tt.prems(2)[symmetric] by (cases g; simp_all)
 then show ?case by (simp add:derives.pt)
next
 case cr then show ?case by (cases g; auto intro:derives.pc)
next
 case dl then show ?case by (cases g; auto intro:derives.pl)
next
 case dr then show ?case by (cases g; auto intro:derives.pr)
next
 case ar then show ?case by (cases g; simp_all)
next
 case er then show ?case by (cases g; simp_all)
qed (auto dest:good_no)

lemma toU: "derives W g ==> U (ruleP ` W) (formP g)"
proof (induction rule:derives.induct)
 case (pa p b W)
 have m:"ruleP (p,b):ruleP ` W" using pa.hyps by blast
 show ?case by (simp only:formP.simps,rule uil[OF m[unfolded ruleP.simps] pa.IH],rule seq.ax,simp add:atomicF_def,simp)
qed (auto intro:seq.tt seq.cr seq.dl seq.dr seq.ir)

section \<open>Membership in the hereditary Harrop fragment\<close>

lemma goalP: "GP (formP g) (formP g)"
proof (induction g)
 case PT show ?case using flex[of "symb 2"] by simp
next
 case (PA p) show ?case using flex[of "predP p"] by simp
next
 case (PI p b g)
 have "DP (ruleP (p,b)) (ruleP (p,b))" using clause[OF PI.IH(1),of "predP p"] by (simp add:atomicF_def)
 then show ?case using PI.IH(2) by (simp,blast intro:gi)
qed (auto intro:gc gd)
lemma clauseP: "DP (ruleP (p,b)) (ruleP (p,b))"
 using clause[OF goalP[of b],of "predP p"] by (simp add:atomicF_def)
lemma direct_LJ: "LJ (ruleP ` W) (formP g) = U (ruleP ` W) (formP g)"
 by (intro iffI,erule transform[OF _ _ goalP],auto simp:paired_def intro:clauseP forget)

text \<open>The sequent relations do not inspect types on these connectives.
With the usual types for the chosen names and binary connectives,
the translations also inhabit the typed HOHH fragment.\<close>
lemma binaryP:
 "C i=Arr propT (Arr propT propT) ==> hasTy C propT a ==> hasTy C propT b ==>
  hasTy C propT (symb i \<bullet> a \<bullet> b)"
 by (rule typed_application[OF typed_application[OF typed_sym]]; assumption)

theorem direct_hohh4:
 assumes oT:"sortOf 0=propT" and c:"C 3=Arr propT (Arr propT propT)"
 and d:"C 4=Arr propT (Arr propT propT)"
 shows "hohh4 (ruleP ` set P) (formP g)"
proof -
 have atom:"!!p. hasTy C propT (predP p)" using names[of 0] oT by simp
 have top:"hasTy C propT (symb 2)"
  by (rule typed_sym[OF topT])
 have imp:"!!x y. hasTy C propT x ==> hasTy C propT y ==> hasTy C propT (impF x y)"
  using binaryP[OF arrT] by simp
 have t:"hasTy C propT (formP f)" for f
 proof (induction f)
  case PT show ?case unfolding formP.simps by (rule top)
 next
  case PA show ?case unfolding formP.simps by (rule atom)
 next
  case PC show ?case unfolding formP.simps by (rule binaryP[OF c PC.IH])
 next
  case PO show ?case unfolding formP.simps by (rule binaryP[OF d PO.IH])
 next
  case PI show ?case unfolding formP.simps by (rule imp[OF imp[OF PI.IH(1) atom] PI.IH(2)])
 qed
 have r:"hasTy C propT (ruleP x) & DP (ruleP x) (ruleP x)" for x
 proof (cases x)
  case (Pair p b)
  show ?thesis unfolding Pair ruleP.simps by (rule conjI,rule imp[OF t atom],rule clauseP[unfolded ruleP.simps])
 qed
 show ?thesis unfolding hohh4_def by (intro conjI, simp, blast intro:r[THEN conjunct1] r[THEN conjunct2],rule t,rule goalP)
qed

lemma direct_derives: "U (ruleP ` W) (formP g) = derives W g"
 by (intro iffI,erule reflectP[OF _ _ refl],simp add:goodP_def,erule toU)

end
end
