import WilfSparseSporadicCount

/-! Least representatives of the residue classes and the last occupied levels below the conductor. -/

set_option pp.fullNames true

namespace WilfNumericalSemigroupConjecture.SparseDefect

open Finset AddSubmonoid
open scoped Classical

variable {m : ℕ} {S : AddSubmonoid ℕ}

def residue (hm : 0 < m) (x : ℕ) : Fin m := ⟨x%m,Nat.mod_lt _ hm⟩

def point (m : ℕ) (q i : ℕ) : ℕ := m*q+i

theorem split_point (hm : 0 < m) (x : ℕ) : point m (x/m) (residue hm x).val=x := by
  simpa [point,residue,add_comm] using Nat.mod_add_div x m

theorem point_residue (hm : 0 < m) (q : ℕ) (i : Fin m) : residue hm (point m q i.val)=i := by
  apply Fin.ext
  simp [residue,point,Nat.add_mod,Nat.mod_eq_of_lt i.isLt]

theorem point_div (hm : 0 < m) (q : ℕ) (i : Fin m) : point m q i.val/m=q := by
  rw [point,Nat.add_comm,Nat.add_mul_div_left _ _ hm,Nat.div_eq_of_lt i.isLt,Nat.zero_add]

theorem point_exists (hS : IsNumericalSemigroup S) (hm : 0 < m) (i : Fin m) :
    ∃ q,point m q i.val∈S := by
  refine ⟨conductor S,hS.mem_of_conductor_le ?_⟩
  exact (Nat.le_mul_of_pos_left (conductor S) hm).trans (Nat.le_add_right _ _)

noncomputable def level (hS : IsNumericalSemigroup S) (hm : 0 < m) (i : Fin m) :=
  Nat.find (point_exists hS hm i)

theorem level_mem (hS : IsNumericalSemigroup S) (hm : 0 < m) (i : Fin m) :
    point m (level hS hm i) i.val∈S := Nat.find_spec (point_exists hS hm i)

theorem level_le_iff (hS : IsNumericalSemigroup S) (hm : 0 < m) (hmem : m∈S)
    (i : Fin m) (q : ℕ) : level hS hm i ≤ q ↔ point m q i.val∈S := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
    have he : point m q i.val=point m (level hS hm i) i.val+m*k := by rw [hk]; unfold point; ring
    rw [he]
    exact S.add_mem (level_mem hS hm i) (multiple_mem hmem k)
  · exact Nat.find_min' (point_exists hS hm i)

def ceiling (K s i : ℕ) := K+if i ≤ s then 1 else 0

theorem point_below {K s : ℕ} (hs : s < m) (i : Fin m) (q : ℕ) :
    point m q i.val < m*K+s+1 ↔ q < ceiling K s i.val := by
  have hi := i.isLt
  unfold point ceiling
  by_cases h : i.val ≤ s <;> simp only [h,if_true,if_false,Nat.add_zero]
  all_goals constructor
  all_goals intro hq
  · by_contra! hk
    have hle := Nat.mul_le_mul_left m hk
    rw [Nat.mul_add,Nat.mul_one] at hle
    omega
  · have hle := Nat.mul_le_mul_left m (show q ≤ K by omega)
    omega
  · by_contra! hk
    have hle := Nat.mul_le_mul_left m hk
    omega
  · have hle := Nat.mul_le_mul_left m (show q+1 ≤ K by omega)
    rw [Nat.mul_add,Nat.mul_one] at hle
    omega

theorem level_le_ceiling (hS : IsNumericalSemigroup S) (hm : 0 < m) {K s : ℕ} (hs : s < m)
    (hc : conductor S=m*K+s+1) (i : Fin m) : level hS hm i ≤ ceiling K s i.val := by
  apply Nat.find_min' (point_exists hS hm i)
  apply hS.mem_of_conductor_le
  rw [hc]
  exact Nat.le_of_not_gt (fun h => (Nat.lt_irrefl _ ((point_below hs i _).mp h)))

theorem frobenius_gap (hS : IsNumericalSemigroup S) {f : ℕ} (hc : conductor S=f+1) : f∉S := by
  intro hf
  have h : conductor S ≤ f := Nat.sInf_le (show ∀ x, f ≤ x → x∈S from fun x hx => by
    rcases hx.eq_or_lt with rfl|hh
    · exact hf
    · exact hS.mem_of_conductor_le (by omega))
  omega

#print axioms WilfNumericalSemigroupConjecture.SparseDefect.level_le_iff
#print axioms WilfNumericalSemigroupConjecture.SparseDefect.point_below

end WilfNumericalSemigroupConjecture.SparseDefect
