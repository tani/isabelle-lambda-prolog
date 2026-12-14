theory Checks imports Export begin
lemma global_type:
 assumes h:"inj j" "agrees j C H" "substitution j E R H s"
 shows "H \<turnstile> s i : sig j C E R i"
proof (cases "i\<in>range j")
 case True then obtain x where "i=j x" by auto
 then show ?thesis using h by (simp add:sig_def substitution_def)
next
 case False then show ?thesis using h by (auto simp:sig_def substitution_def agrees_def)
qed

lemma parallel_preservation:
 assumes w:"\<And>i. H \<turnstile> s i : C i"
 shows "ctx L C \<turnstile> t : T \<Longrightarrow> ctx L H \<turnstile> parS (length L) s t : T"
proof (induction t arbitrary:T L)
 case (Var i)
 show ?case
 proof (cases "i<length L")
  case True then show ?thesis using Var.prems by (auto simp:ctx_def)
 next
  case False
  then have eq: "T=C (i-length L)" using Var.prems by (auto simp:ctx_def)
  have rr:"ctx L H \<turnstile> rn ((+) (length L)) (s (i-length L)) : C (i-length L)"
    apply (rule rn_type[where G=H and H="ctx L H" and f="(+) (length L)" and t="s (i-length L)" and T="C (i-length L)"])
     apply (rule w)
    by simp
  show ?thesis using rr False eq by simp
 qed
next
 case (Abs t)
 obtain A B where h:"T=Arr A B" "ctx (A#L) C \<turnstile> t : B" using Abs.prems by (auto simp:ctx_cons)
 show ?case using Abs.IH[OF h(2)] by (auto simp:h ctx_cons)
qed auto
theorem instance_preservation:
 "inj j \<Longrightarrow> agrees j C H \<Longrightarrow> substitution j E R H s \<Longrightarrow> ctx L (sig j C E R) \<turnstile> t : T \<Longrightarrow>
  ctx L H \<turnstile> parS (length L) s t : T"
 by (rule parallel_preservation[OF global_type],assumption+)

text \<open>A functional argument supplied in eta-long form. In the local context
  f : o to o the source equation is X (\<lambda>y. f y) = f c.\<close>
abbreviation oTy where "oTy \<equiv> Atom 0"
abbreviation fTy where "fTy \<equiv> Arr oTy oTy"
abbreviation src1 :: source where
 "src1 \<equiv> [([fTy],oTy,Var 2 \<degree> D (Var 1 \<degree> Var 0),Var 0 \<degree> Var 1)]"
lemma functional_argument:
 "Miller meta (\<lambda>_. oTy) (\<lambda>_. [fTy]) (\<lambda>_. 0) src1"
proof -
 let ?C="\<lambda>_::nat. oTy"
 let ?E="\<lambda>_::nat. [fTy]"
 let ?R="\<lambda>_::nat. (0::nat)"
 let ?G="ctx [fTy] (sig meta ?C ?E ?R)"
 have meta_zero:"meta 0=1" by (simp add:meta_def)
 have r:"0\<notin>range meta" by (auto simp:meta_def)
 have z0:"sig meta ?C ?E ?R 0=oTy" by (simp add:sig_def r)
 have z1:"sig meta ?C ?E ?R 1=Arr fTy oTy" unfolding sig_def using fill_in[OF meta_inj,of ?C "\<lambda>x. telescope (?E x) (Atom (?R x))" 0] by (simp add:meta_zero)
 have g:"?G 0=fTy" "?G 1=oTy" "?G 2=Arr fTy oTy"
   by (simp_all add:ctx_def z0 z1[unfolded One_nat_def])
 have a:"cp ?C ?E ?R [fTy] (Flex 0 [0]) oTy" by (rule cFlex) (auto simp:args_def)
 have b:"cp ?C ?E ?R [fTy] (ApplyC (BoundC 0) (ConstC 0)) oTy"
   by (rule cBase,rule cApp[where A=oTy],rule cBound[of 0 "[fTy]",simplified],rule cBase,rule cConst)
 have ta:"?G \<turnstile> Var 2 \<degree> D (Var 1 \<degree> Var 0) : oTy"
   by (rule typing.App[where T=fTy],rule typing.Var,rule g(3),rule typing.Abs,rule typing.App[where T=oTy]) (auto simp:g g(2)[unfolded One_nat_def])
 have tb:"?G \<turnstile> Var 0 \<degree> Var 1 : oTy" by (rule typing.App[where T=oTy]) (auto simp:g g(2)[unfolded One_nat_def])
 have te:"?G \<turnstile> Var 2 \<degree> Var 0 : oTy" by (rule typing.App[where T=fTy]) (auto simp:g g(2)[unfolded One_nat_def])
 have cv:"nf (Var 2 \<degree> D (Var 1 \<degree> Var 0))=nf (Var 2 \<degree> Var 0)"
  unfolding conversion_iff[OF ta te,symmetric]
  by (rule cv_APP,rule rtranclp.rtrancl_refl,rule cv_sym,use eta_expand[of "Var 0"] in simp)
 show ?thesis unfolding Miller_def
  apply (rule exI[of _ "[([fTy],oTy,Flex 0 [0],ApplyC (BoundC 0) (ConstC 0))]"])
  by (simp add:presentation_def represents_def a b meta_inj r ta[unfolded One_nat_def numeral_2_eq_2] tb[unfolded One_nat_def numeral_2_eq_2] cv[unfolded One_nat_def numeral_2_eq_2] meta_zero One_nat_def numeral_2_eq_2 del:ctx_cons)
qed
end
