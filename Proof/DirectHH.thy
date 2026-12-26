theory DirectHH imports Uniformization begin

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

abbreviation predP where "predP p == eig 0 p"
fun formP where
 "formP PT=symb 2"
| "formP (PA p)=predP p"
| "formP (PC a b)=conjF (formP a) (formP b)"
| "formP (PO a b)=disjF (formP a) (formP b)"
| "formP (PI p b g)=impF (impF (formP b) (predP p)) (formP g)"
fun ruleP where "ruleP (p,b)=impF (formP b) (predP p)"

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
end

fun coreP where
 "coreP PT=Done"
| "coreP (PA p)=Call p (Global p)"
| "coreP (PC a b)=Both (coreP a) (coreP b)"
| "coreP (PO a b)=Either (coreP a) (coreP b)"
| "coreP (PI p b g)=Local p [] (Global p) (coreP b) (coreP g)"
fun compileP where "compileP (p,b)=Rule p [] (Global p) (coreP b)"
fun closureP where "closureP (p,b)=Cl p [] (Global p) (coreP b) []"
lemma dbP: "set (map closeRule (map compileP P)) = closureP ` set P"
 by (induction P) (auto split:prod.splits)
lemma targetP: "target (coreP f) p a ==> f=PA p"
 by (cases f; auto)
lemma memberP:
 "Cl p X h b z : closureP ` W ==> EX g. (p,g):W & b=coreP g & X=[] & z=[]"
 by auto

lemma decodeP:
 "hh R d L e g Z Q V S ==> g=coreP f ==> set d=closureP ` W ==> e=[] ==> derives W f"
proof (induction arbitrary:f W rule:hh.induct)
 case (backchain g p a X h b z d)
 have f:"f=PA p" using targetP backchain.prems(1) backchain.hyps(1) by blast
 obtain u where t:"(p,u):W" "b=coreP u" "X=[]" "z=[]"
  using memberP[OF backchain.hyps(2)[unfolded backchain.prems(2)]] by blast
 show ?case unfolding f by (rule derives.pa[OF t(1)],rule backchain.IH[OF t(2) backchain.prems(2)],simp add:t alloc_def)
next
 case imply then show ?case by (cases f; auto intro:derives.pi)
next
 case both then show ?case by (cases f; auto intro:derives.pc)
next
 case first then show ?case by (cases f; auto intro:derives.pl)
next
 case second then show ?case by (cases f; auto intro:derives.pr)
next
 case truth then show ?case by (cases f; auto intro:derives.pt)
next
 case equal then show ?case by (cases f; auto)
next
 case generic then show ?case by (cases f; auto)
next
 case witness then show ?case by (cases f; auto)
qed

abbreviation envP :: env where "envP == \<lambda>_. propT"
lemma typedP: "wellTyped envP (map compileP P) [] (coreP g)"
proof -
 have v:"!!f. checkG (rigidEnv envP) [] (coreP f)"
  by (induct_tac f) (simp_all add:rigidEnv_def)
 show ?thesis by (auto simp:wellTyped_def goal_iff[symmetric] v infer_iff[symmetric] rigidEnv_def)
qed
lemma witnessP: "witnesses envP [] envP Var"
 by (simp add:witnesses_def agrees_def substitution_def doms_def results_def entry_def typing.Var)

abbreviation eqP where "eqP p == ([],propT,Global (2*p),Global (2*p))"
definition storeP :: "pool => bool" where "storeP Q = (ALL q:set Q. EX p. q=eqP p)"
lemma poolP: "storeP Q ==> poolOk envP [] Q"
 by (auto simp:storeP_def poolOk_def list_all_iff infer_iff[symmetric] world_fixed rigidEnv_def)
lemma acceptP: "accepts envP (doms []) (results []) [] propT (Var (2*p))"
proof -
 have v:"!!G i. G \<turnstile> Var i : G i" by (rule typing.Var,rule refl)
 have t:"ctx [] (sig meta envP (doms []) (results [])) \<turnstile> Var (2*p) : propT"
  using v[of "world envP []" "2*p"] by (simp add:world_eq[symmetric] world_fixed rigidEnv_def)
 have c:"cp envP (doms []) (results []) [] (ConstC (2*p)) propT"
  by (rule cBase,rule cConst)
 have e:"2*p ~: range meta" unfolding meta_def by (auto; presburger)
 show ?thesis unfolding accepts_iff[OF t]
  by (rule exI[where x="ConstC (2*p)"],simp add:represents_def c t e del:ctx_nil)
qed
lemma patternP: "storeP Q ==> fragment envP [] Q"
proof -
 assume a:"storeP Q"
 have t:"list_all (correctEq (world envP [])) Q"
  using poolP[OF a] unfolding poolOk_def by (metis append_Nil2)
 show ?thesis unfolding pattern_guard[OF t,symmetric]
  using a by (auto simp:list_all_iff storeP_def acceptP)
qed
lemma pushP: "storeP Q ==> guarded envP [] Var [] Q [] propT (Global (2*p)) (Global (2*p)) (eqP p#Q)"
proof -
 assume a:"storeP Q"
 have b:"storeP (eqP p#Q)" using a by (auto simp:storeP_def)
 show ?thesis using patternP[OF b] by (simp add:guarded_def constrain_def Let_def poolP[OF b] patternP[OF b] matchesHH_def)
qed

lemma encodeP:
 "derives W g ==> set d=closureP ` W ==> storeP Q ==>
 EX S. storeP S & hh (guarded envP [] Var) d [] [] (coreP g) [] Q [] S"
proof (induction arbitrary:d Q rule:derives.induct)
 case pt then show ?case by (auto intro:hh.truth)
next
 case (pc W a b)
 obtain M where m:"storeP M" "hh (guarded envP [] Var) d [] [] (coreP a) [] Q [] M"
  using pc.IH(1)[OF pc.prems] by blast
 show ?case using pc.IH(2)[OF pc.prems(1) m(1)] by (auto intro:hh.both[OF m(2)])
next
 case pl show ?case using pl.IH[OF pl.prems] by (auto intro:hh.first)
next
 case pr show ?case using pr.IH[OF pr.prems] by (auto intro:hh.second)
next
 case (pi p b W a)
 have e:"set (Cl p [] (Global p) (coreP b) []#d)=closureP ` insert (p,b) W"
  by (simp add:pi.prems)
 show ?case using pi.IH[OF e pi.prems(2)] by (auto intro:hh.imply)
next
 case (pa p b W)
 have m:"Cl p [] (Global p) (coreP b) [] : set d"
  using imageI[OF pa.hyps(1),of closureP] by (simp add:pa.prems)
 have q:"storeP (eqP p#Q)" using pa.prems(2) by (auto simp:storeP_def)
 obtain S where s:"storeP S" "hh (guarded envP [] Var) d [] [] (coreP b) [] (eqP p#Q) [] S"
  using pa.IH[OF pa.prems(1) q] by blast
 show ?case
  apply (rule exI[where x=S],rule conjI[OF s(1)])
  apply (rule hh.backchain[OF _ m,where a="Global p" and U="eqP p#Q"])
    apply simp
   apply (simp add:extend_def pushP[OF pa.prems(2)])
  apply (simp add:extend_def alloc_def s)
  done
qed

lemma admissibleP:
 "derives (set P) g ==> EX S. admissibleHH envP (map compileP P) [] (coreP g) [] envP Var S & fragment envP [] S"
 unfolding admissibleHH_def
 by (drule encodeP[OF _ dbP,where Q="[]"],simp add:storeP_def,
     auto simp:typedP witnessP alloc_def intro:patternP)

lemma from_uniformP:
 "uniform envP (map compileP P) [] (coreP g) V H s ==> derives (set P) g"
 unfolding uniform_def by (elim conjE,erule decodeP[OF _ refl dbP],simp add:alloc_def)

context signatureHH begin

text \<open>The sequent relations do not inspect types on these connectives.
With the usual types for the chosen names and binary connectives,
the translations also inhabit the typed HOHH fragment.\<close>
lemma binaryP:
 "C i=Arr propT (Arr propT propT) ==> hasTy C propT a ==> hasTy C propT b ==>
  hasTy C propT (symb i \<bullet> a \<bullet> b)"
proof -
 have app:"!!A B f x. hasTy C (Arr A B) f ==> hasTy C A x ==> hasTy C B (f \<bullet> x)"
  unfolding hasTy_def by (auto simp:qa.abs_eq intro:typing.App)
 assume h:"C i=Arr propT (Arr propT propT)" and a:"hasTy C propT a" and b:"hasTy C propT b"
 have s:"hasTy C (Arr propT (Arr propT propT)) (symb i)"
  unfolding hasTy_def symb.abs_eq using h by (blast intro:typing.Var)
 show ?thesis by (rule app[OF app[OF s a] b])
qed

theorem direct_hohh4:
 assumes oT:"sortOf 0=propT" and c:"C 3=Arr propT (Arr propT propT)"
 and d:"C 4=Arr propT (Arr propT propT)"
 shows "hohh4 (ruleP ` set P) (formP g)"
proof -
 have atom:"!!p. hasTy C propT (predP p)" using names[of 0] oT by simp
 have top:"hasTy C propT (symb 2)"
  unfolding hasTy_def symb.abs_eq using topT by (blast intro:typing.Var)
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

theorem direct_uniform:
 "U (ruleP ` set P) (formP g) =
  (EX V H s. uniform envP (map compileP P) [] (coreP g) V H s)"
 unfolding direct_derives using admissibleP[of P g] admissible_uniform from_uniformP by blast

theorem direct_sound:
 "(V,S,K,m):set (executeWam n envP (map compileP P) [] (coreP g)) ==>
  LJ (ruleP ` set P) (formP g)"
 unfolding direct_LJ direct_derives by (drule machine_uniform,erule from_uniformP)

theorem direct_complete:
 "LJ (ruleP ` set P) (formP g) ==>
  EX S K m k. ALL n>=k.
    ([],S,K,m):set (executeWam n envP (map compileP P) [] (coreP g)) &
    ([],S,K,m):set (executeNaive n envP (map compileP P) [] (coreP g))"
 unfolding direct_LJ direct_derives
 by (drule admissibleP,elim exE conjE,drule computed_answer,assumption,blast)

theorem direct_machine_iff:
 "LJ (ruleP ` set P) (formP g) =
  (EX n V S K m. (V,S,K,m):set (executeWam n envP (map compileP P) [] (coreP g)))"
 by (intro iffI,drule direct_complete,elim exE,drule spec,erule impE,rule order_refl,
     blast,elim exE,erule direct_sound)

text \<open>Calling p installs a local rule for q whose body calls r.
The caller supplies r only for the left conjunct.\<close>
lemma scoped_example:
 "EX n V S K m. (V,S,K,m):set (executeWam n envP
    (map compileP [(p,PI q (PA r) (PA q))]) []
    (coreP (PC (PI r PT (PA p)) PT)))"
 unfolding direct_machine_iff[symmetric] direct_LJ direct_derives
 by (rule derives.pc,rule derives.pi,rule derives.pa[where b="PI q (PA r) (PA q)"],simp,
     rule derives.pi,rule derives.pa[where b="PA r"],simp,
     rule derives.pa[where b=PT],simp,rule derives.pt,rule derives.pt)

ML \<open>
val _ = if null (Thm_Deps.all_oracles @{thms direct_hohh4 scoped_example direct_uniform direct_sound direct_complete direct_machine_iff})
 then writeln "Direct HH: no oracle dependencies" else error "Unexpected oracle dependency"
\<close>
end
end
