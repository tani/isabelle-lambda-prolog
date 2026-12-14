theory Decode imports End_To_End begin
text \<open>On the Miller domain, the argument of a flexible head reduces to a
  variable even when the argument has higher type and is eta-expanded.\<close>
fun coordD where "coordD (Var i)=i" | "coordD _=0"
fun push where
 "push (Flex x js) u a=Flex x (coordD (nf u)#js)"
| "push f u a=ApplyC f a"
fun decode :: "(nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> dB \<Rightarrow> canon" where
 "decode j n (Var i)=(if i<n then BoundC i else
    if i-n \<in> range j then Flex (inv j (i-n)) [] else ConstC (i-n))"
| "decode j n (D t)=LambdaC (decode j (Suc n) t)"
| "decode j n (f \<degree> a)=push (decode j n f) a (decode j n a)"
lemma push_rigid: "headP (intern f) \<Longrightarrow> push f u a=ApplyC f a" by (cases f) auto
lemma nf_var: "nf (Var i)=Var i"
proof -
 have "nf_rel (Var i) (nf (Var i))" by (rule nf_correct[where G="\<lambda>_. Atom 0" and T="Atom 0"]) auto
 then show ?thesis unfolding nf_rel_def by (blast dest:var_star)
qed
lemma decode_spine:
 assumes i:"inj j"
 shows "G (n+j x)=telescope (map G js) T \<Longrightarrow>
    \<exists>u. neu G u T \<and> spine js (Var (n+j x)) \<simeq> u \<and> decode j n u=Flex x js"
proof (induction js arbitrary:T)
 case Nil then show ?case by (intro exI[of _ "Var (n+j x)"]) (auto simp:i intro:NVar)
next
 case (Cons k js)
 obtain f where f:"neu G f (Arr (G k) T)" "spine js (Var (n+j x)) \<simeq> f" "decode j n f=Flex x js"
   using Cons.IH[of "Arr (G k) T"] Cons.prems by (simp only:list.map telescope.simps,blast)
 obtain a where a:"lng G a (G k)" "Var k \<simeq> a" using expand_long[OF NVar[OF refl,where G=G and i=k]] by blast
 have n:"nf a=Var k" using conversion_iff[OF typing.Var[OF refl,where env=G and x=k] long_type(1)[OF a(1)]] a(2)
   by (metis nf_var)
 show ?case
  by (rule exI[of _ "f \<degree> a"],intro conjI,rule NApp[OF f(1) a(1)],
      simp only:spine.simps,rule cv_APP[OF f(2) a(2)],simp add:n f)
qed
lemma decode_long:
 assumes i:"inj j"
 shows "cp C E R L a T \<Longrightarrow> clean j a \<Longrightarrow>
  \<exists>u. lng (ctx L (sig j C E R)) u T \<and> codeD j (length L) a \<simeq> u \<and> decode j (length L) u=a"
 "cr C E R L a T \<Longrightarrow> clean j a \<Longrightarrow>
  \<exists>u. neu (ctx L (sig j C E R)) u T \<and> codeD j (length L) a \<simeq> u \<and> decode j (length L) u=a"
proof (induction rule:cp_cr.inducts)
 case (cFlex js L x)
 let ?G="ctx L (sig j C E R)"
 have "?G (length L+j x)=telescope (map ?G js) (Atom (R x))" using cFlex i by (simp add:mapped sig_def)
 then show ?case using decode_spine[OF i,of ?G "length L" x js "Atom (R x)"]
   by (simp only:codeD.simps,blast intro:Base)
next
 case (cConst L c)
 then show ?case by (rule_tac x="Var (length L+c)" in exI) (auto intro:NVar simp:sig_def)
next
 case (cBound k L)
 then show ?case by (rule_tac x="Var k" in exI) (auto intro:NVar simp:ctx_bound)
next
 case (cApp L f A B a)
 have r:"headP (intern f)" using cApp by (blast dest:cp_pattern(2))
 let ?G="ctx L (sig j C E R)"
 obtain g where g:"neu ?G g (Arr A B)" "codeD j (length L) f \<simeq> g" "decode j (length L) g=f"
  using cApp by (simp only:clean.simps,blast)
 obtain b where b:"lng ?G b A" "codeD j (length L) a \<simeq> b" "decode j (length L) b=a"
  using cApp by (simp only:clean.simps,blast)
 show ?case unfolding codeD.simps
   by (rule exI[of _ "g \<degree> b"],intro conjI,rule NApp[OF g(1) b(1)],rule cv_APP[OF g(2) b(2)],simp add:g b push_rigid[OF r])
next
 case (cLam A L t B)
 obtain u where u:"lng (ctx (A#L) (sig j C E R)) u B" "codeD j (length (A#L)) t \<simeq> u" "decode j (length (A#L)) u=t"
  using cLam by (simp only:clean.simps,blast)
 show ?case unfolding codeD.simps
   by (rule exI[of _ "D u"],intro conjI,rule LAbs, use u(1) in \<open>simp only:ctx_cons\<close>,rule cv_ABS,use u(2) in \<open>simp only:length_Cons\<close>,use u(3) in simp)
qed (blast intro:Base)
definition fromD where
 "fromD j C E R L T t=decode j (length L) (canonNF (ctx L (sig j C E R)) T t)"
lemma decode_correct:
 assumes i:"inj j" and r:"represents j C E R L T t a"
 shows "fromD j C E R L T t=a"
proof -
 let ?G="ctx L (sig j C E R)"
 have h:"cp C E R L a T" "clean j a" "?G \<turnstile> t : T" "nf t=nf (codeD j (length L) a)"
   using r unfolding represents_def by blast+
 obtain u where u:"lng ?G u T" "codeD j (length L) a \<simeq> u" "decode j (length L) u=a"
   using decode_long(1)[OF i h(1,2)] by blast
 have eq:"t \<simeq> codeD j (length L) a" using conversion_iff[OF h(3) code_type(1)[OF i h(1,2)]] h(4) by blast
 have "canonNF ?G T t=u" using canonNF_ok[OF h(3)] cv_trans[OF eq u(2)] u(1)
   by (meson long_unique(1) cv_trans cv_sym)
 then show ?thesis unfolding fromD_def using u(3) by simp
qed
definition prepare :: "(nat \<Rightarrow> nat) \<Rightarrow> env \<Rightarrow> tel \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> source \<Rightarrow> batch" where
 "prepare j C E R S=map (\<lambda>(L,T,t,u). (L,T,fromD j C E R L T t,fromD j C E R L T u)) S"
lemma prepare_correct:
 "presentation j C E R S Q \<Longrightarrow> prepare j C E R S=Q"
 unfolding presentation_def prepare_def
 apply (elim conjE)
 apply (erule list_all2_induct)
  apply simp
 by (auto split:prod.splits intro:decode_correct)
definition Miller where
 "Miller j C E R S \<longleftrightarrow> (\<exists>Q. presentation j C E R S Q)"
lemma prepared: "Miller j C E R S \<Longrightarrow> presentation j C E R S (prepare j C E R S)"
 unfolding Miller_def by (metis prepare_correct)
definition typedUnify where
 "typedUnify j C E R S =
  (case miller (arity E) (internal (erase (prepare j C E R S))) of
   No \<Rightarrow> None
   | Yes s M \<Rightarrow> Some (residual E M,theta j E (residual E M) (mgu (arity E) s M)))"
theorem typed_sound_mgu:
 "Miller j C E R S \<Longrightarrow> typedUnify j C E R S=Some (K,m) \<Longrightarrow> rawMGU j C E R S K m"
 by (auto simp:typedUnify_def split:answer.splits intro:end_to_end[OF prepared])
theorem typed_complete:
 "Miller j C E R S \<Longrightarrow> (typedUnify j C E R S=None \<longleftrightarrow> \<not>solvable j C E R S)"
 using failure_exact[OF prepared,of j C E R S] by (auto simp:typedUnify_def unifyC_def split:answer.splits)
end
