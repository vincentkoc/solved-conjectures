import Mathlib

/-! # The prescribed floor and ceiling sizes in a balanced partition -/

open scoped Pointwise

open Finset
namespace Green51ColouredSubbases

def balanced_quota (k L : ℕ) (i : Fin L) : ℕ :=
  k/L + if i.val<k%L then 1 else 0

theorem quota_total (k L : ℕ) (pos : 0<L) : ∑ i,balanced_quota k L i=k := by
  classical
  let j : Fin L := ⟨k%L,Nat.mod_lt _ pos⟩
  have filter_eq : univ.filter (fun i : Fin L => i.val<k%L)=Iio j := by
    ext i
    simp [j,Fin.lt_def]
  simp only [balanced_quota,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    sum_boole,Nat.cast_id,filter_eq,Fin.card_Iio]
  exact (Nat.add_comm _ _).trans (Nat.mod_add_div k L)

theorem quota_floor (k L : ℕ) (i : Fin L) : k/L ≤ balanced_quota k L i := Nat.le_add_right _ _

theorem quota_ceiling (k L : ℕ) (i : Fin L) : balanced_quota k L i ≤ k/L+1 := by
  unfold balanced_quota
  split <;> omega

end Green51ColouredSubbases

#print axioms Green51ColouredSubbases.balanced_quota
#print axioms Green51ColouredSubbases.quota_total
#print axioms Green51ColouredSubbases.quota_floor
#print axioms Green51ColouredSubbases.quota_ceiling
