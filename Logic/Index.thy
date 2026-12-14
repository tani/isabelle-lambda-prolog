theory Index imports Operational begin

fun path :: "nat \<Rightarrow> bool list" where
  "path 0 = []"
| "path (Suc n) = odd n # path (n div 2)"

fun decode :: "bool list \<Rightarrow> nat" where
  "decode [] = 0"
| "decode (b#bs) = Suc (2 * decode bs + (if b then 1 else 0))"

lemma decode_path [simp]: "decode (path n) = n"
  apply (induction n rule: path.induct)
  apply (simp only: path.simps decode.simps)
  apply (simp only: path.simps decode.simps)
  by (simp only: odd_iff_mod_2_eq_one split: if_splits; presburger)

lemma path_eq [simp]: "(path n=path m) \<longleftrightarrow> n=m"
  by (metis decode_path)

datatype 'a indexT = Tip | Bin "'a indexT" "'a list" "'a indexT"

fun lookupT :: "'a indexT \<Rightarrow> bool list \<Rightarrow> 'a list" where
  "lookupT Tip _ = []"
| "lookupT (Bin a xs b) [] = xs"
| "lookupT (Bin a xs b) (p#ps) = lookupT (if p then b else a) ps"

fun pushT :: "bool list \<Rightarrow> 'a \<Rightarrow> 'a indexT \<Rightarrow> 'a indexT" where
  "pushT [] x Tip = Bin Tip [x] Tip"
| "pushT [] x (Bin a xs b) = Bin a (x#xs) b"
| "pushT (p#ps) x Tip =
    (if p then Bin Tip [] (pushT ps x Tip) else Bin (pushT ps x Tip) [] Tip)"
| "pushT (p#ps) x (Bin a xs b) =
    (if p then Bin a xs (pushT ps x b) else Bin (pushT ps x a) xs b)"

lemma lookup_push [simp]:
  "lookupT (pushT ps x t) qs =
     (if qs=ps then x#lookupT t qs else lookupT t qs)"
proof (induction ps arbitrary: t qs)
  case Nil then show ?case by (cases t; cases qs; auto)
next
  case (Cons p ps) then show ?case by (cases t; cases qs; auto split: if_splits)
qed

end
