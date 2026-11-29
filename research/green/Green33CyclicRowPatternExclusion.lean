import Green33CyclicProperSupport
import Green33SupportMaskPerturbation

/-! Convert the classical obstruction for a reversible cyclic difference set
into an integer sum-row certificate, including even cyclic orders. -/
namespace Green33SupportStability
open Finset Green33SupportProfile
open scoped Classical

theorem no_cyclic_pattern (M:ℕ+) (S:Finset (ZMod M)) (two:2≤S.card) (missing:S.card<M.val-1)
    (c:ZMod M) (L:ℕ) (center:(reflectedRow S c).card=S.card)
    (off:∀ z,z≠c → (reflectedRow S z).card=L) : False := by
  have count:=off_row_count S c L center off
  rw [ZMod.card] at count
  have lp:0<L := by
    by_contra! zero
    have eq:L=0:=by omega
    rw [eq,mul_zero,add_zero] at count
    nlinarith only [two,count]
  have : Nontrivial (ZMod M) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [ZMod.card];omega)
  obtain ⟨a,ne⟩:=exists_ne c
  have bound:(reflectedRow S a).card≤S.card := card_le_card (filter_subset ..)
  rw [off a ne] at bound
  have identity (z:ZMod M):row (bit S) z=((reflectedRow S z).card:ℝ) := by
    simpa only [one_pow,mul_one] using uniform_row_count S (bit S) 1
      (fun x h=>by simp [bit,h]) (fun x h=>by simp [bit,h]) z
  have floor (z:ZMod M) : (L:ℝ)≤row (bit S) z := by
    rw [identity]
    by_cases eq:z=c
    · rw [eq,center];exact_mod_cast bound
    · rw [off z eq]
  have gap:=cyclic_strict_floor M S (bit S) L (by exact_mod_cast lp)
    (fun x h=>by simp [bit,h]) floor two missing
  have total:(S.card:ℝ)^2=S.card+((M.val-1:ℕ):ℝ)*L := by exact_mod_cast count
  rw [Nat.cast_sub (show 1≤M.val by omega),Nat.cast_one] at total
  have mass:(∑ x,bit S x)=(S.card:ℝ) := by simp [bit]
  rw [mass] at gap
  nlinarith only [gap,congrArg (fun r:ℝ=>(S.card:ℝ)*r) total]

#print axioms no_cyclic_pattern
end Green33SupportStability
