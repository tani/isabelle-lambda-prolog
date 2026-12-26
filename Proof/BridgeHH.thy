theory BridgeHH imports Uniformization HOHH "HOL-Library.Countable" begin

section \<open>Ground encoding of core judgments\<close>

instance LambdaType.type :: countable by countable_datatype
instance expr :: countable by countable_datatype
instance goal :: countable by countable_datatype
instance bindingD :: countable by countable_datatype
instance closure :: countable by countable_datatype

datatype judgement = J "closure list" types frameEnv goal types pool types pool
instance judgement :: countable by countable_datatype

fun holdsJ where "holdsJ R (J d L e g Z Q W S) = hh R d L e g Z Q W S"

text \<open>Ground Horn presentation of the two-level judgment. Each
clause is a single local inference schema instance. Neither provability
nor the result of running the program is consulted to form a clause.\<close>
inductive edge :: "checkHH => judgement list => judgement => bool" for R where
 unitJ: "edge R [] (J d L e Done Z Q Z Q)"
| eqn: "R Z Q L T (atL L e a) (atL L e b) S ==> edge R [] (J d L e (Eq T a b) Z Q Z S)"
| pair: "edge R [J d L e a Z Q W M,J d L e b W M V S] (J d L e (Both a b) Z Q V S)"
| inl: "edge R [J d L e a Z Q V S] (J d L e (Either a b) Z Q V S)"
| inr: "edge R [J d L e b Z Q V S] (J d L e (Either a b) Z Q V S)"
| gen: "edge R [J d (A#L) (Eigen (length L)#e) a Z Q V S] (J d L e (AllG A a) Z Q V S)"
| wit: "edge R [J d L (alloc Z L [A] e) a (extend Z L [A]) Q V S] (J d L e (ExG A a) Z Q V S)"
| loc: "edge R [J (Cl p X h b e#d) L e a Z Q V S] (J d L e (Local p X h b a) Z Q V S)"
| bc: "target g p a ==> Cl p X h b z : set d ==>
 R (extend Z L X) Q L propT (atL L e a) (atL L (alloc Z L X z) h) M ==>
 edge R [J d L (alloc Z L X z) b (extend Z L X) M V S] (J d L e g Z Q V S)"

lemma edge_sound: "edge R xs j ==> list_all (holdsJ R) xs ==> holdsJ R j"
 by (induction rule:edge.induct) (auto intro:hh.intros)

definition codeJ :: "judgement => qt" where "codeJ j = eig 0 (to_nat j)"
lemma codeJ_inj[simp]: "(codeJ i=codeJ j) = (i=j)" by (simp add:codeJ_def)
lemma codeJ_atom[simp]: "atomicF (codeJ i)" by (simp add:codeJ_def atomicF_def)
lemma codeJ_pos[simp]: "pos (codeJ i) = codeJ i" by (simp add:codeJ_def)
fun premisesJ where
 "premisesJ []=symb 2"
| "premisesJ (x#xs)=conjF (codeJ x) (premisesJ xs)"
definition rulesJ where
 "rulesJ R = {f. EX xs j. edge R xs j & f=impF (premisesJ xs) (codeJ j)}"

section \<open>Reflection into the core judgment\<close>

definition modelJ where
 "modelJ R P = (ALL f:P. f:rulesJ R | (EX j. f=codeJ j & holdsJ R j))"
definition trueJ where
 "trueJ R g = ((ALL j. g=codeJ j --> holdsJ R j) &
                (ALL xs. g=premisesJ xs --> list_all (holdsJ R) xs))"
lemma model_atom:
 "modelJ R P ==> atomicF g ==> g:P ==> trueJ R g"
proof -
 assume m:"modelJ R P" and a:"atomicF g" and h:"g:P"
 obtain j where j:"g=codeJ j" "holdsJ R j"
  using m[unfolded modelJ_def,rule_format,OF h] a by (auto simp:rulesJ_def)
 show ?thesis unfolding trueJ_def j(1)
  apply (intro conjI allI impI)
   apply (simp add:j(2))
  subgoal for xs by (cases xs; simp add:codeJ_def)
  done
qed
lemma model_step:
 "modelJ R P ==> impF a b:P ==> trueJ R a ==> modelJ R (insert b P)"
proof -
 assume p:"modelJ R P" and h:"impF a b:P" and t:"trueJ R a"
 have k:"impF a b : rulesJ R" using p[unfolded modelJ_def,rule_format,OF h] by (auto simp:codeJ_def)
 obtain xs j where e:"edge R xs j" "a=premisesJ xs" "b=codeJ j"
  using k by (auto simp:rulesJ_def)
 have "holdsJ R j" using t e edge_sound unfolding trueJ_def by blast
 then show ?thesis using p e(3) unfolding modelJ_def by blast
qed
lemma model_no:
 "modelJ R P ==> conjF a b:P ==> False"
 "modelJ R P ==> allF i c:P ==> False"
 unfolding modelJ_def by (drule bspec,assumption,auto simp:rulesJ_def codeJ_def)+
lemma true_conj:
 "trueJ R a ==> trueJ R b ==> trueJ R (conjF a b)"
 unfolding trueJ_def
 apply (intro conjI allI impI)
  apply (simp add:codeJ_def)
 subgoal for xs by (cases xs; simp; blast)
 done
lemma true_right:
 "trueJ R (symb 2)" "trueJ R (disjF a b)" "trueJ R (impF a b)"
 "trueJ R (allF i b)" "trueJ R (exF i b)"
 unfolding trueJ_def
 apply (auto simp:codeJ_def)
 subgoal for xs by (cases xs; simp)
 subgoal for xs by (cases xs; simp)
 subgoal for xs by (cases xs; simp)
 subgoal for xs by (cases xs; simp)
 subgoal for xs by (cases xs; simp)
 done

context signatureHH begin
lemma typed_code:
 "sortOf 0=propT ==> hasTy C propT (codeJ j)"
 using names[of 0 "to_nat j"] by (simp add:codeJ_def)
lemma typed_rules:
 assumes s:"sortOf 0=propT" and c:"C 3=Arr propT (Arr propT propT)" and h:"f:rulesJ R"
 shows "hasTy C propT f"
proof -
 obtain xs j where f:"f=impF (premisesJ xs) (codeJ j)" using h unfolding rulesJ_def by blast
 have p:"hasTy C propT (premisesJ xs)"
  by (induction xs) (simp only:premisesJ.simps,rule typed_sym[OF topT],
    simp only:premisesJ.simps,rule typed_application[OF typed_application[OF typed_sym[OF c] typed_code[OF s]]],assumption)
 show ?thesis unfolding f using typed_application[OF typed_application[OF typed_sym[OF arrT] p] typed_code[OF s,of j]] by simp
qed

lemma reflectJ:
 "U P g ==> modelJ R P ==> trueJ R g"
proof (induction rule:seq.induct)
 case ax then show ?case by (meson model_atom)
next
 case il then show ?case by (meson model_step)
qed (auto intro:true_right true_conj dest:model_no)

section \<open>Finite support and uniform proofs\<close>

definition supportsJ where
 "supportsJ R j = (EX P. finite P & P <= rulesJ R & U P (codeJ j))"
lemma collectJ:
 "list_all (supportsJ R) xs ==> EX P. finite P & P <= rulesJ R & U P (premisesJ xs)"
proof (induction xs)
 case Nil show ?case by (intro exI[where x="{}"]) (simp add:seq.tt)
next
 case (Cons x xs)
 obtain P where p:"finite P" "P <= rulesJ R" "U P (codeJ x)"
  using Cons.prems by (auto simp:supportsJ_def)
 obtain Q where q:"finite Q" "Q <= rulesJ R" "U Q (premisesJ xs)" using Cons.prems Cons.IH by auto
 have u:"U (P Un Q) (premisesJ (x#xs))"
  by (simp only:premisesJ.simps,rule seq.cr,rule weakenU[OF p(3)],blast,rule weakenU[OF q(3)],blast)
 show ?case using p q u by (intro exI[where x="P Un Q"]) auto
qed
lemma support_step:
 assumes e:"edge R xs j" and a:"list_all (supportsJ R) xs"
 shows "supportsJ R j"
proof -
 obtain P where p:"finite P" "P <= rulesJ R" "U P (premisesJ xs)" using collectJ[OF a] by blast
 let ?f="impF (premisesJ xs) (codeJ j)"
 have f:"?f:rulesJ R" using e unfolding rulesJ_def by blast
 have u:"U (insert ?f P) (codeJ j)"
  by (rule uil[where a="premisesJ xs" and b="codeJ j"],simp,rule weakenU[OF p(3)],blast,rule seq.ax,simp,simp)
 show ?thesis unfolding supportsJ_def using p f u by (intro exI[where x="insert ?f P"]) auto
qed
lemma compileJ:
 "hh R d L e g Z Q W S ==> supportsJ R (J d L e g Z Q W S)"
proof (induction rule:hh.induct)
 case truth show ?case by (rule support_step[OF edge.unitJ],simp)
next
 case equal show ?case by (rule support_step,rule edge.eqn,rule equal.hyps,simp)
next
 case (both d L e a Z Q W M b V S)
 show ?case by (rule support_step[OF edge.pair[where W=W and M=M]],simp add:both.IH)
next
 case first show ?case by (rule support_step[OF edge.inl],simp add:first.IH)
next
 case second show ?case by (rule support_step[OF edge.inr],simp add:second.IH)
next
 case generic show ?case by (rule support_step[OF edge.gen],simp add:generic.IH)
next
 case witness show ?case by (rule support_step[OF edge.wit],simp add:witness.IH)
next
 case imply show ?case by (rule support_step[OF edge.loc],simp add:imply.IH)
next
 case backchain show ?case by (rule support_step[OF edge.bc[where R=R, OF backchain.hyps(1,2,3)]],simp add:backchain.IH)
qed
lemma support_iff: "supportsJ R j = holdsJ R j"
proof
 assume "supportsJ R j"
 then obtain P where p:"P <= rulesJ R" "U P (codeJ j)" unfolding supportsJ_def by blast
 have m:"modelJ R P" using p(1) unfolding modelJ_def by blast
 show "holdsJ R j" using reflectJ[OF p(2) m] unfolding trueJ_def by blast
next
 assume "holdsJ R j" then show "supportsJ R j" by (cases j) (simp add:compileJ)
qed
lemma positive_premises[simp]: "pos (premisesJ xs)=premisesJ xs"
 by (induction xs) auto
lemma rule_grammar:
 "f:rulesJ R ==> D4 (\<lambda>_. f)"
proof -
 assume "f:rulesJ R"
 then obtain xs j where f:"f=impF (premisesJ xs) (codeJ j)" unfolding rulesJ_def by blast
 show ?thesis unfolding f
  by (rule rule4[where a="\<lambda>_. premisesJ xs" and b="\<lambda>_. codeJ j"],rule atom4,
      simp add:positive4_def,simp add:rigid4_def positive4_def)
qed
lemma translateJ:
 assumes p:"finite P" "P <= rulesJ R"
 shows "LJ P (codeJ j) = U P (codeJ j)"
proof -
 have g:"G4 (\<lambda>_. codeJ j)" by (rule atom4,simp add:positive4_def)
 show ?thesis
 proof (rule hohh_uniformization[OF p(1) _ g])
  fix a assume "a:P"
  then have "D4 (\<lambda>_. a)" using p(2) rule_grammar by blast
  then show "EX d. D4 d & d []=a" by (intro exI[where x="\<lambda>_. a"]) simp
 qed
qed

text \<open>A fixed (possibly infinite) presentation for each check relation.
Every provable query has a finite support, even though the set of all
local schema instances need not be finite.\<close>
theorem full_rules:
 "LJ (rulesJ R) (codeJ j) = U (rulesJ R) (codeJ j)"
proof -
 have p:"paired (rulesJ R) (rulesJ R)"
 proof (unfold paired_def,intro ballI)
  fix a assume h:"a:rulesJ R"
  have "DP a a" using grammar(2)[OF rule_grammar[OF h]] by simp
  then show "EX b:rulesJ R. DP a b" using h by blast
 qed
 have g:"GP (codeJ j) (codeJ j)" using flex[of "codeJ j"] by simp
 show ?thesis by (intro iffI,erule transform[OF _ p g],erule forget)
qed
theorem fixed_U:
 "U (rulesJ R) (codeJ j) = holdsJ R j"
proof
 assume u:"U (rulesJ R) (codeJ j)"
 have m:"modelJ R (rulesJ R)" by (simp add:modelJ_def)
 show "holdsJ R j" using reflectJ[OF u m] unfolding trueJ_def by blast
next
 assume "holdsJ R j"
 then have "supportsJ R j" by (simp add:support_iff)
 then show "U (rulesJ R) (codeJ j)" unfolding supportsJ_def by (blast intro:weakenU)
qed
abbreviation rootJ where
 "rootJ P X g V S == J (map closeRule P) [] (alloc [] [] X []) g X [] V S"
theorem fixed_uniform:
 "uniform A P X g V H s = (wellTyped A P X g & witnesses A V H s &
 U (rulesJ (plain s)) (codeJ (rootJ P X g V [])))"
 by (simp add:uniform_def fixed_U)

definition sequentJ where
 "sequentJ R j = (EX F. finite F & F <= rulesJ R & LJ F (codeJ j))"
lemma sequent_iff: "sequentJ R j = holdsJ R j"
 unfolding support_iff[symmetric] sequentJ_def supportsJ_def by (meson translateJ)
theorem U_uniform:
 "uniform A P X g V H s = (wellTyped A P X g & witnesses A V H s &
 (EX F. finite F & F <= rulesJ (plain s) & U F (codeJ (rootJ P X g V []))))"
 unfolding uniform_def supportsJ_def[symmetric] by (simp add:support_iff)

section \<open>From guarded sequents to execution\<close>

text \<open>The guarded translation adds local pattern and scope checks
at equality and resolution nodes. It is independent of search depth.\<close>
definition sourceJ where
 "sourceJ A P X g V H s S = (wellTyped A P X g & witnesses A V H s &
   fragment A V S & sequentJ (guarded A V s) (rootJ P X g V S))"
lemma source_admissible:
 "sourceJ A P X g V H s S = (admissibleHH A P X g V H s S & fragment A V S)"
 by (simp add:sourceJ_def sequent_iff admissibleHH_def conj_assoc conj_left_commute conj_commute)
lemma source_sol:
 "sourceJ A P X g V H s S = (proves A P X g V S & solves A V S H s)"
 by (simp only:source_admissible correspondence)
theorem machine_to_LJ:
 assumes r:"(V,S,K,m):set (executeWam n A P X g)"
 shows "sourceJ A P X g V (sig meta A K (results V)) m S"
 and "sequentJ (plain m) (rootJ P X g V [])"
proof -
 have h:"proves A P X g V S" "principalFor A V S K m" using wam_sound[OF r] by auto
 show "sourceJ A P X g V (sig meta A K (results V)) m S"
  using h by (simp add:source_sol rawMGU_def target_agrees)
 show "sequentJ (plain m) (rootJ P X g V [])"
  using machine_uniform[OF r] by (simp add:sequent_iff uniform_def)
qed

theorem LJ_to_machine:
 assumes src:"sourceJ A P X g V H s S"
 shows "EX K m k d. principalFor A V S K m & substitution meta K (results V) H d &
   (ALL i. s i \<simeq> parS 0 d (m i)) &
   (ALL n>=k. (V,S,K,m):set (executeWam n A P X g))"
proof -
 note h = src[unfolded source_sol]
 show ?thesis using end_to_end_factor[OF conjunct1[OF h] conjunct2[OF h]] by blast
qed

theorem LJ_machine_iff:
 "(EX H s. sourceJ A P X g V H s S) =
  (EX n K m. (V,S,K,m):set (executeWam n A P X g))"
proof
 assume "EX H s. sourceJ A P X g V H s S"
 then obtain H s where h:"sourceJ A P X g V H s S" by blast
 show "EX n K m. (V,S,K,m):set (executeWam n A P X g)"
  using LJ_to_machine[OF h] by (meson order_refl)
next
 assume "EX n K m. (V,S,K,m):set (executeWam n A P X g)"
 then show "EX H s. sourceJ A P X g V H s S" using machine_to_LJ(1) by blast
qed

section \<open>Limit of the native reading\<close>

text \<open>A native connective-for-connective reading is not complete.
The object-logic witness for existential P. P may be a formula, whereas
the core can only resolve a dynamic atom against an available clause.\<close>
lemma empty_dynamic:
 "~ hh R [] L e (Dyn t) Z Q V S"
 by (intro notI, erule hh.cases, simp_all)
lemma empty_prop:
 "~ uniform A [] [] (ExG propT (Dyn (Slot 0))) V H s"
 unfolding uniform_def
 by (intro notI,elim conjE,erule hh.cases, simp_all add:target.simps empty_dynamic)
theorem native_separation:
 "sortOf i=propT ==> U {} (exF i ident4) &
  ~ (EX V H s. uniform A [] [] (ExG propT (Dyn (Slot 0))) V H s)"
 by (simp add:prop_example empty_prop)
end
ML \<open>
val _ = if null (Thm_Deps.all_oracles @{thms signatureHH.typed_rules signatureHH.fixed_uniform signatureHH.native_separation signatureHH.U_uniform
  signatureHH.LJ_machine_iff signatureHH.machine_to_LJ signatureHH.LJ_to_machine})
 then writeln "HOHH ground bridge: no oracle dependencies" else error "Unexpected oracle dependency"
\<close>
end
