import Green51OneHoleExtensionCounts
import Green51SparseCountLogBounds

/-! # Sparse-slice population bounds from freely extending a single missing-direction row -/

open scoped Pointwise

namespace Green51SparseRootEntropy
open Finset Real Green51OneHoleRoots Green51BoundaryPairs Green51ExceptionalRoots Green51SparseRootExamples
open scoped Classical Pointwise
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

theorem unique_count_cap {k : ℕ} (hk : 0 < k) (large : 1 < Fintype.card V) :
    (uniqueRows V k).card ≤ (Fintype.card V).choose k := by
  have inc : uniqueRows V k ⊆ (univ : Finset V).powersetCard k := by
    intro B h
    exact mem_powersetCard.mpr ⟨subset_univ _,(unique_rows_data hk large B h).1⟩
  simpa using card_le_card inc

theorem log_population_upper {d m : ℕ} (hd : 0 < d) (small : d≤ m) (ord : Fintype.card V=8*m)
    (pos : 0 < (uniqueRows V (4*d)).card) :
    Real.log (uniqueRows V (4*d)).card ≤ (4*(d:ℝ))*(Real.log ((m:ℝ)/d)+Real.log 2+1) := by
  have h := unique_count_cap (V:=V) (by omega : 0<4*d) (by omega)
  rw [ord] at h
  have hi := (cast_log_upper pos h).trans (choose_log_cap (by omega : 0<4*d) (show 4*d≤8*m by omega))
  have rd : (0:ℝ)< d := by exact_mod_cast hd
  have rm : (0:ℝ)< m := by exact_mod_cast hd.trans_le small
  push_cast at hi
  rw [show (8*(m:ℝ))/(4*d)=((m:ℝ)/d)*2 by ring,Real.log_mul (by positivity) (by norm_num)] at hi
  linarith

theorem log_population_lower {d m b U : ℕ} (hb : b<4*d) (small : 4*d≤ m)
    (bound : (4*m-b).choose (4*d-b) ≤ U) :
    (4*d-b:ℕ)*Real.log ((m:ℝ)/(4*d)) ≤ Real.log U := by
  have pos : 0 < 4*d-b := by omega
  have room : 2*(4*d-b)≤4*m-b := by omega
  have avail := Nat.choose_pos (show 4*d-b≤4*m-b by omega)
  have rd : (0:ℝ)< d := by exact_mod_cast (show 0< d by omega)
  have rm : (0:ℝ)< m := by exact_mod_cast (show 0< m by omega)
  have rp : (0:ℝ)<(4*d-b:ℕ) := by exact_mod_cast pos
  have a : ((4*d-b:ℕ):ℝ)≤4*d := by exact_mod_cast (show 4*d-b≤4*d by omega)
  have c : 2*(m:ℝ)≤(4*m-b:ℕ) := by exact_mod_cast (show 2*m≤4*m-b by omega)
  have cmp : (m:ℝ)/(4*d) ≤ (4*m-b:ℕ)/(2*(4*d-b:ℕ):ℝ) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left a rm.le,mul_le_mul_of_nonneg_right c rd.le]
  exact (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) cmp) rp.le).trans
    ((choose_log_floor pos room).trans (cast_log_upper avail bound))

end Green51SparseRootEntropy

#print axioms Green51SparseRootEntropy.unique_count_cap
#print axioms Green51SparseRootEntropy.log_population_upper
#print axioms Green51SparseRootEntropy.log_population_lower
