import WieferichPowerLifts
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Nat.ChineseRemainder

/-! First and mixed second moments for individual residues on a translated interval. -/
namespace WieferichPrime.BaseDensity
open Finset

def hits (A N m t : ℕ) := ((Ico A (A+N)).filter (fun a => a ≡ t [MOD m])).card

theorem hits_error (A N t : ℕ) {m : ℕ} (hm : 0 < m) :
    |(hits A N m t : ℝ) - (N:ℝ)/m| ≤ 1 := by
  let u : ℚ := ((A:ℚ)-t)/m
  let v : ℚ := ((A:ℚ)+N-t)/m
  have huv : u ≤ v := div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  have he := Nat.Ico_filter_modEq_card A (A+N) hm t
  push_cast at he
  change ((hits A N m t : ℕ):ℤ) = max (⌈v⌉-⌈u⌉) 0 at he
  rw [max_eq_left (sub_nonneg.mpr (Int.ceil_mono huv))] at he
  have hq : (hits A N m t:ℚ) = (⌈v⌉:ℚ)-(⌈u⌉:ℚ) := by exact_mod_cast he
  have hd : (N:ℚ)/m=v-u := by dsimp [u,v];ring
  have hb : |(hits A N m t:ℚ)-(N:ℚ)/m|≤1 := by
    rw [hq,hd,abs_le]
    constructor <;> linarith [Int.le_ceil u,Int.ceil_lt_add_one u,Int.le_ceil v,Int.ceil_lt_add_one v]
  have hemb := (Rat.cast_le (K:=ℝ)).2 hb
  simpa using hemb

def flag (m t a : ℕ) : ℝ := if a ≡ t [MOD m] then 1 else 0

theorem sum_flag (A N m t : ℕ) : ∑ a ∈ Ico A (A+N), flag m t a = (hits A N m t : ℝ) := by
  classical
  simp [flag,hits,Finset.sum_boole]

theorem mixed_error (A N u v : ℕ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (cop : m.Coprime n) :
    |(∑ a ∈ Ico A (A+N), flag m u a * flag n v a) - (N:ℝ)/(m*n)| ≤ 1 := by
  let k := Nat.chineseRemainder cop u v
  have point (a : ℕ) : flag m u a * flag n v a = flag (m*n) k.val a := by
    have eqn : (a ≡ u [MOD m] ∧ a ≡ v [MOD n]) ↔ a ≡ k.val [MOD m*n] := by
      rw [←Nat.modEq_and_modEq_iff_modEq_mul cop]
      exact and_congr ⟨fun h => h.trans k.property.1.symm, fun h => h.trans k.property.1⟩
        ⟨fun h => h.trans k.property.2.symm,fun h => h.trans k.property.2⟩
    simp only [flag,←eqn]
    split_ifs <;> simp_all
  simp_rw [point]
  rw [sum_flag]
  exact_mod_cast hits_error A N k.val (Nat.mul_pos hm hn)

#print axioms WieferichPrime.BaseDensity.hits_error
#print axioms WieferichPrime.BaseDensity.sum_flag
#print axioms WieferichPrime.BaseDensity.mixed_error
end WieferichPrime.BaseDensity
