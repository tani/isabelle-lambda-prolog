theory Principal imports Bridge begin
lemma allow_less: "allow (\<lambda>i. i<n) = (\<lambda>i. i<Suc n)"
 by (rule ext,rename_tac i,case_tac i) auto

lemma read_typed:
 assumes w: "typedSub C K R w"
 shows "ot C K R G u T \<Longrightarrow> G=(!) L \<Longrightarrow> within (\<lambda>i. i<length L) u \<Longrightarrow>
 ctx L C \<turnstile> readD (length L) w u : T \<and>
 packD (length L) (readD (length L) w u)=graft (enc K w) u"
proof (induction arbitrary:L rule:ot.induct)
 case (opm G js x)
 have a: "args L js (K x)" using opm by (auto simp:args_def)
 have t: "ctx (K x) C \<turnstile> w x : Atom (R x)" using w by (simp add:typedSub_def)
 show ?case
   apply (simp only:readD.simps graft.simps enc_def)
   apply (intro conjI)
   apply (rule rn_type[OF t],rule wk_type[OF a])
   apply (rule pack_wk[OF _ wk_len[OF a]])
   using a by (simp add:args_def)
next
 case (ol G A b B)
 have e: "G\<langle>0:A\<rangle>=(!) (A#L)" using ol.prems(1) by (rule_tac ext,rename_tac i,case_tac i) auto
 show ?case using ol.IH[OF e] ol.prems(2) by (auto simp:allow_less ctx_cons)
qed (auto simp:ctx_bound)
definition plugD where "plugD E u d x=readD (length (E x)) d (u x)"
lemma graft_ren:
 "ot C K R G t T \<Longrightarrow> graft (enc K w) (ren f t) = ren f (graft (enc K w) t)"
proof (induction arbitrary:f rule:ot.induct)
 case (opm G js x)
 show ?case
   apply (simp only:ren.simps graft.simps ren_comp ren_equal enc_def)
   apply (rule within_mono[OF pack_scope])
   using opm.hyps by (metis nth_map comp_apply length_map)
qed auto
definition out where
 "out C E R K u \<longleftrightarrow> (\<forall>x. ot C K R (formal E x) (u x) (Atom (R x)) \<and>
                          within (\<lambda>i. i<length (E x)) (u x))"
lemma read_out:
 assumes ou:"out C E R K u" and d:"typedSub C K R w"
 shows "typedSub C E R (plugD E u w)" "enc E (plugD E u w) x=graft (enc K w) (u x)"
proof -
 have a:"\<And>i. ot C K R ((!) (E i)) (u i) (Atom (R i))"
  "\<And>i. within (\<lambda>j. j<length (E i)) (u i)" using ou unfolding out_def formal_def[abs_def] by blast+
 show "typedSub C E R (plugD E u w)" unfolding typedSub_def plugD_def using read_typed[OF d a(1) refl a(2)] by blast
 show "enc E (plugD E u w) x=graft (enc K w) (u x)"
   using read_typed[OF d a(1)[of x] refl a(2)] by (simp add:enc_def plugD_def)
qed
lemma view_graft:
 assumes ou:"out C E R K u" and d:"typedSub C K R w"
 shows "view (enc E (plugD E u w)) t=graft (enc K w) (view u t)"
proof (induction t)
 case (Flex x js)
 have a:"ot C K R (formal E x) (u x) (Atom (R x))" using ou unfolding out_def by blast
 show ?case by (simp only:view.simps read_out(2)[OF ou d] graft_ren[OF a])
qed auto
theorem all_instances:
 assumes p:"miller_input C E R Q" and ou:"out C E R K u"
 and s:"solves (arity E) (erase Q) u" and d:"typedSub C K R w"
 shows "unifies C E R Q (plugD E u w)"
proof (rule unpack_solution[OF p read_out(1)[OF ou d]])
 show "solves (arity E) (erase Q) (enc E (plugD E u w))"
   unfolding solves_def using s unfolding solves_def
   apply (intro conjI)
   apply (simp add:arity_def enc_def pack_scope)
   by (auto simp:view_graft[OF ou d] split:prod.splits)
qed

lemma strengthen:
 "ctx L C \<turnstile> t : T \<Longrightarrow> within (\<lambda>i. f i<length U \<and> U!(f i)=L!i) (packD (length L) t) \<Longrightarrow>
  \<exists>s. ctx U C \<turnstile> s : T \<and> packD (length U) s=ren f (packD (length L) t)"
proof (induction t arbitrary:L U f T)
 case (Var i)
 show ?case
 proof (cases "i<length L")
  case True then show ?thesis using Var.prems
    by (intro exI[of _ "Var (f i)"]) (auto simp:ctx_def)
 next
  case False then show ?thesis using Var.prems
    by (intro exI[of _ "Var (length U+(i-length L))"]) (auto simp:ctx_def)
 qed
next
 case (App a b)
 obtain A where h:"ctx L C \<turnstile> a : Arr A T" "ctx L C \<turnstile> b : A" using App.prems(1) by auto
 show ?case using App.IH(1)[OF h(1),of f U] App.IH(2)[OF h(2),of f U] App.prems(2)
   by (simp only:packD.simps within.simps ren.simps,metis typing.App packD.simps(2))
next
 case (Abs a)
 obtain A B where h:"T=Arr A B" "ctx (A#L) C \<turnstile> a : B" using Abs.prems(1) by (auto simp:ctx_cons)
 have eq: "(\<lambda>i. up f i<length (A#U) \<and> (A#U)!(up f i)=(A#L)!i) =
            allow (\<lambda>i. f i<length U \<and> U!(f i)=L!i)"
   by (rule ext,rename_tac i,case_tac i) auto
 have sub: "within (\<lambda>i. up f i<length (A#U) \<and> (A#U)!(up f i)=(A#L)!i) (packD (length (A#L)) a)"
   unfolding eq using Abs.prems(2) by simp
 obtain s where s:"ctx (A#U) C \<turnstile> s : B" "packD (length (A#U)) s=ren (up f) (packD (length (A#L)) a)"
   using Abs.IH[OF h(2) sub] by blast
 show ?case using s h(1) by (intro exI[of _ "D s"]) (auto simp:ctx_cons)
qed
lemma compressed_typed:
 assumes t:"typedSub C E R w" and a:"admiss M (enc E w)"
 shows "\<exists>d. typedSub C (residual E M) R d \<and> enc (residual E M) d=compress (arity E) M (enc E w)"
proof -
 let ?K="residual E M"
 let ?c="compress (arity E) M (enc E w)"
 have ex:"\<forall>x. \<exists>s. ctx (?K x) C \<turnstile> s : Atom (R x) \<and> packD (length (?K x)) s=?c x"
 proof
  fix x
  let ?J="coords (arity E) M x"
  have r:"within (\<lambda>i. i\<in>set ?J) (enc E w x)"
    using a enc_scope[of E w] unfolding admiss_def scopeM_def coords_def by (simp add:within_and)
  have h:"ctx (E x) C \<turnstile> w x : Atom (R x)" using t by (simp add:typedSub_def)
  show "\<exists>s. ctx (?K x) C \<turnstile> s : Atom (R x) \<and> packD (length (?K x)) s=?c x"
    unfolding compress_def enc_def
    apply (rule strengthen[OF h])
    apply (rule within_mono[OF r[unfolded enc_def]])
    by (simp add:residual_def rank_ok formal_def)
 qed
 obtain d where d:"\<forall>x. ctx (?K x) C \<turnstile> d x : Atom (R x) \<and> packD (length (?K x)) (d x)=?c x"
   using choice[OF ex] by blast
 show ?thesis by (rule exI[of _ d]) (use d in \<open>auto simp:typedSub_def enc_def fun_eq_iff\<close>)
qed

definition principalD where
 "principalD C E R Q K u \<longleftrightarrow> out C E R K u \<and>
   (\<forall>d. typedSub C K R d \<longrightarrow> unifies C E R Q (plugD E u d)) \<and>
   (\<forall>w. unifies C E R Q w \<longrightarrow> (\<exists>d. typedSub C K R d \<and> (\<forall>x. w x \<simeq> plugD E u d x)))"

theorem typed_principal:
 assumes p:"miller_input C E R Q" and ok:"miller (arity E) (internal (erase Q))=Yes s M"
 shows "principalD C E R Q (residual E M) (mgu (arity E) s M)"
proof -
 let ?u="mgu (arity E) s M"
 let ?K="residual E M"
 have pp:"patterns (arity E) (erase Q)" by (rule erase_patterns[OF p])
 have st:"solves (arity E) (erase Q) ?u" using mgu_solves[OF ok] solutions_iff[OF pp] by blast
 have sc:"admiss (scopeM (arity E)) ?u" using mgu_solves[OF ok] unfolding solution_def by blast
 have ou:"out C E R ?K ?u"
   using typed_mgu[OF ok erase_typed[OF p sc]] sc unfolding out_def admiss_def scopeM_def arity_def by blast
 show ?thesis unfolding principalD_def
 proof (intro conjI allI impI)
  show "out C E R ?K ?u" by fact
 next
  fix d assume "typedSub C ?K R d"
  then show "unifies C E R Q (plugD E ?u d)" by (rule all_instances[OF p ou st])
 next
  fix w assume sol:"unifies C E R Q w"
  let ?z="normSub C E R w"
  let ?v="enc E ?z"
  have t:"typedSub C E R w" using sol unfolding unifies_def by blast
  have z:"typedSub C E R ?z" unfolding typedSub_def by (blast intro:long_type(1) norm_valid(1)[OF t])
  have v:"solution (arity E) (internal (erase Q)) ?v"
    using norm_solves[OF p sol] solutions_iff[OF pp] by blast
  have f:"admiss M ?v \<and> ?v=applyS s ?v" by (rule factors[OF ok v])
  obtain d where d:"typedSub C ?K R d" "enc ?K d=compress (arity E) M ?v"
    using compressed_typed[OF z conjunct1[OF f]] by blast
  have g:"\<And>i. enc E (plugD E ?u d) i=?v i"
    unfolding read_out(2)[OF ou d(1)] d(2) unfolding mgu_def applyS_def
    by (subst graft_denote[OF conjunct1[OF f] enc_scope],metis applyS_def f)
  show "\<exists>d. typedSub C ?K R d \<and> (\<forall>x. w x \<simeq> plugD E ?u d x)"
  proof (intro exI[of _ d] conjI allI)
   show "typedSub C ?K R d" by fact
   fix x
   have "plugD E ?u d x=?z x" using g[of x] unfolding enc_def by (rule pack_inj)
   then show "w x \<simeq> plugD E ?u d x" using norm_valid(2)[OF t,of x] by simp
  qed
 qed
qed

theorem unifyC_principal:
 "miller_input C E R Q \<Longrightarrow> unifyC (arity E) (erase Q)=Some u \<Longrightarrow> \<exists>K. principalD C E R Q K u"
 by (auto simp:unifyC_def split:answer.splits intro:typed_principal)
theorem unifyC_complete:
 "miller_input C E R Q \<Longrightarrow> unifies C E R Q w \<Longrightarrow> \<exists>u. unifyC (arity E) (erase Q)=Some u"
 by (metis completeC erase_patterns norm_solves option.exhaust)
end
