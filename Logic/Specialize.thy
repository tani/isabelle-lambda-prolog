theory Specialize imports "LP_Kernel.Scope" begin

text \<open>A closed image can be propagated into a subsequent equation even if
  the application of the still uninstantiated variable is not a pattern.
  Only a value forced by every solution of the prefix is eligible.\<close>
fun rigid where
 "rigid k (Var i)=(i<k \<or> meta (indexD (i-k))\<noteq>i-k)"
| "rigid k (a \<degree> b)=(rigid k a \<and> rigid k b)"
| "rigid k (D t)=rigid (Suc k) t"
lemma rigid_fix:
 assumes h:"substitution meta E R H d"
 shows "rigid k t \<Longrightarrow> parS k d t=t"
proof (induction t arbitrary:k)
 case (Var i)
 have r:"i\<ge>k \<Longrightarrow> i-k\<notin>range meta" using Var.prems by auto
 show ?case using h r by (auto simp:substitution_def)
qed auto
abbreviation solves where
 "solves C Z Q H s \<equiv> agrees meta C H \<and> rawSol meta (doms Z) (results Z) H (map eraseEq Q) s"
definition forced where
 "forced C Z Q i t \<longleftrightarrow> viable C Z Q \<and> rigid 0 t \<and> (\<forall>H s. solves C Z Q H s \<longrightarrow> nf (s i)=t)"
definition frozen where
 "frozen C Z Q i=(if \<exists>t. forced C Z Q i t then Some (THE t. forced C Z Q i t) else None)"
lemma sol_type: "solves C Z Q H s \<Longrightarrow> H \<turnstile> s i : world C Z i"
 by (auto simp:rawSol_def world_eq intro:global_type meta_inj)
lemma sol_nf: "solves C Z Q H s \<Longrightarrow> s i \<simeq> nf (s i)"
 using nf_correct[OF sol_type] unfolding nf_rel_def by (blast intro:cv_red)
lemma forced_iff:
 assumes b:"backend C Z Q=YesMGU (K,m)"
 shows "forced C Z Q i t \<longleftrightarrow> rigid 0 t \<and> normalize (m i)=t"
proof -
 have v:"viable C Z Q" and mg:"rawMGU meta C (doms Z) (results Z) (map eraseEq Q) K m"
   using backend_ok[OF b] by blast+
 have h:"solves C Z Q (sig meta C K (results Z)) m" using mg by (simp add:rawMGU_def target_agrees)
 have eq:"normalize (m i)=nf (m i)" by (rule normalize_correct[OF sol_type[OF h]])
 show ?thesis unfolding forced_def eq
 proof (intro iffI)
  assume "viable C Z Q \<and> rigid 0 t \<and> (\<forall>H s. solves C Z Q H s \<longrightarrow> nf (s i)=t)"
  then show "rigid 0 t \<and> nf (m i)=t" using h by blast
 next
  assume a:"rigid 0 t \<and> nf (m i)=t"
  show "viable C Z Q \<and> rigid 0 t \<and> (\<forall>H s. solves C Z Q H s \<longrightarrow> nf (s i)=t)"
  proof (intro conjI allI impI)
   show "viable C Z Q" by fact
   show "rigid 0 t" using a by simp
   fix H s assume u:"solves C Z Q H s"
   obtain d where d:"substitution meta K (results Z) H d" "s i \<simeq> parS 0 d (m i)"
     using mg u unfolding rawMGU_def by blast
   have f:"parS 0 d (nf (m i))=nf (m i)" using a rigid_fix[OF d(1)] by simp
   have l:"parS 0 d (m i) \<simeq> nf (m i)" using par_cv[OF sol_nf[OF h,of i],of 0 d] f by simp
   have w:"s i \<simeq> m i" by (rule cv_trans[OF d(2)],rule cv_trans[OF l],rule cv_sym[OF sol_nf[OF h]])
   show "nf (s i)=t" using conversion_iff[OF sol_type[OF u] sol_type[OF h]] a w by blast
  qed
 qed
qed
definition images :: "verdict \<Rightarrow> nat \<Rightarrow> dB option" where
 "images v=(case v of YesMGU (K,m) \<Rightarrow> (\<lambda>i. let t=normalize (m i) in if rigid 0 t then Some t else None)
   | _ \<Rightarrow> (\<lambda>i. None))"
lemma frozen_code[code]:
 "frozen C Z Q=images (backend C Z Q)"
proof (rule ext)
 fix i
 show "frozen C Z Q i=images (backend C Z Q) i"
 proof (cases "acceptsV (backend C Z Q)")
  case True
  then obtain K m where b:"backend C Z Q=YesMGU (K,m)" by (cases "backend C Z Q") auto
  have single:"\<And>x. (THE t. x=t)=(x::dB)" by (rule the_equality) auto
  show ?thesis by (cases "rigid 0 (normalize (m i))") (auto simp:frozen_def images_def b forced_iff[OF b] Let_def single)
 next
  case False
  then have "\<not>viable C Z Q" by (simp add:consistent)
  then show ?thesis using False by (cases "backend C Z Q") (auto simp:frozen_def forced_def images_def)
 qed
qed
fun quoteD :: "env \<Rightarrow> nat \<Rightarrow> ty \<Rightarrow> dB \<Rightarrow> expr" where
 "quoteD G k T (Var i)=(if i<k then Bound i else Global (i-k))"
| "quoteD G k T (f \<degree> a)=Apply (quoteD G k (headT G f) f) (quoteD G k (domainT (headT G f)) a)"
| "quoteD G k T (D t)=Bind (domainT T) (quoteD (G\<langle>0:domainT T\<rangle>) (Suc k) (resultT T) t)"
lemma quote_erase:
 "eraseT (k+n) (quoteD G k T t)=rn (\<lambda>i. if i<k then i else n+i) t"
proof (induction t arbitrary:k G T)
 case (Abs t)
 have h:"up (\<lambda>i. if i<k then i else n+i)=(\<lambda>i. if i<Suc k then i else n+i)"
  by (rule ext,rename_tac i,case_tac i) auto
 show ?case by (simp only:quoteD.simps eraseT.simps rn.simps h Abs.IH[of "Suc k",simplified])
qed (auto simp:add.commute)
lemma shifted_rigid:
 "rigid k t \<Longrightarrow> rigid (k+n) (rn (\<lambda>i. if i<k then i else n+i) t)"
proof (induction t arbitrary:k)
 case (Abs t)
 have h:"up (\<lambda>i. if i<k then i else n+i)=(\<lambda>i. if i<Suc k then i else n+i)"
  by (rule ext,rename_tac i,case_tac i) auto
 show ?case using Abs by (simp add:h Abs.IH[of "Suc k",simplified])
next
 case (Var i)
 have h:"n+i-(k+n)=i-k" by arith
 show ?case using Var by (auto simp:h)
qed auto

fun propagate where
 "propagate j G f (Global i)=(if meta (indexD i)=i \<and> indexD i<j then
     case f i of None \<Rightarrow> Global i | Some t \<Rightarrow> quoteD G 0 (G i) t else Global i)"
| "propagate j G f (Apply a b)=Apply (propagate j G f a) (propagate j G f b)"
| "propagate j G f (Bind A b)=Bind A (propagate j G f b)"
| "propagate j G f t=t"
definition constrain where
 "constrain C Z Q L T a b=
   (let u=propagate (length Z) (world C Z) (frozen C Z Q) in (L,T,u a,u b)#Q)"
lemma frozen_ok:
 "frozen C Z Q i=Some t \<Longrightarrow> forced C Z Q i t"
proof -
 assume h:"frozen C Z Q i=Some t"
 then obtain u where a:"forced C Z Q i u" unfolding frozen_def by (auto split:if_splits)
 obtain H s where r:"solves C Z Q H s" using a unfolding forced_def viable_def solvable_def by blast
 have b:"(THE t. forced C Z Q i t)=u" by (rule the_equality, rule a) (use r a in \<open>auto simp:forced_def; metis\<close>)
 show ?thesis using h a by (auto simp:frozen_def b split:if_splits)
qed
lemma propagated:
 assumes s:"solves C Z Q H w"
 shows "parS n w (eraseT n a) \<simeq> parS n w (eraseT n (propagate j G (frozen C Z Q) a))"
proof (induction a arbitrary:n)
 case (Global i)
 show ?case
 proof (cases "frozen C Z Q i")
  case None then show ?thesis by simp
 next
  case (Some t)
  have r:"rigid 0 t" and f:"nf (w i)=t" using frozen_ok[OF Some] s unfolding forced_def by blast+
  have v:"w i \<simeq> t" using sol_nf[OF s,of i] f by simp
  have u:"rigid n (rn ((+) n) t)" using shifted_rigid[OF r,of n] by simp
  have z:"parS n w (rn ((+) n) t)=rn ((+) n) t"
    by (rule rigid_fix[OF _ u]) (use s in \<open>auto simp:rawSol_def\<close>)
  have b:"eraseT n (quoteD G 0 (G i) t)=rn ((+) n) t"
    using quote_erase[of 0 n G "G i" t] by simp
  have q:"parS n w (eraseT n (Global i))=rn ((+) n) (w i)" by simp
  show ?thesis
  proof (cases "meta (indexD i)=i \<and> indexD i<j")
   case True
   have eq:"parS n w (eraseT n (propagate j G (frozen C Z Q) (Global i)))=rn ((+) n) t" by (simp add:True Some b z)
   show ?thesis unfolding q eq by (rule rn_cv[OF v])
  next
   case False then show ?thesis by simp
  qed
 qed
qed (auto intro:cv_APP cv_ABS)
theorem propagation_exact:
 assumes h:"agrees meta C H"
 shows "rawSol meta (doms Z) (results Z) H (map eraseEq (constrain C Z Q L T a b)) w \<longleftrightarrow>
        rawSol meta (doms Z) (results Z) H (map eraseEq ((L,T,a,b)#Q)) w"
proof (cases "solves C Z Q H w")
 case True
 have u:"\<And>x y x' y'. x \<simeq> x' \<Longrightarrow> y \<simeq> y' \<Longrightarrow> (x' \<simeq> y' \<longleftrightarrow> x \<simeq> y)" by (meson cv_trans cv_sym)
 show ?thesis by (simp add:constrain_def Let_def rawSol_def u[OF propagated[OF True] propagated[OF True]])
next
 case False then show ?thesis using h by (auto simp:constrain_def Let_def rawSol_def)
qed
end
