theory DirectHH imports PropHH HOHH begin

section \<open>Compilation and reflection of core proofs\<close>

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

section \<open>Typing and pattern admissibility\<close>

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

section \<open>Realization by guarded proofs\<close>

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

section \<open>End-to-end correspondence\<close>

context signatureHH begin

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
val _ = if null (Thm_Deps.all_oracles @{thms direct_LJ direct_derives direct_hohh4 scoped_example direct_uniform direct_sound direct_complete direct_machine_iff})
 then writeln "Direct HH: no oracle dependencies" else error "Unexpected oracle dependency"
\<close>
end
end
