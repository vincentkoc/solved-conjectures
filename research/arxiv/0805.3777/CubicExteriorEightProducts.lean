import CubicTensorHolorCoordinates
import CubicExteriorMultiplication

/-! An integral eight-product algorithm from the Krishna–Makam determinant identity. -/

set_option pp.fullNames true

namespace Arxiv.«0805.3777».ExteriorRank

def leftFactors : Fin 8 → Fin 4 → ℤ :=
  ![![0, 1, 1, 0],
    ![-1, 0, -1, 0],
    ![0, -1, 0, 0],
    ![-1, 1, 0, 0],
    ![1, 0, 0, 0],
    ![0, 0, 0, 1],
    ![1, 0, 0, 0],
    ![1, 0, 0, 0]]

def rightFactors : Fin 8 → Fin 4 → ℤ :=
  ![![-1, 0, 0, 0],
    ![0, 1, 0, 0],
    ![-1, 0, 1, 0],
    ![0, 0, 1, 0],
    ![0, 1, 1, 0],
    ![1, 0, 0, 0],
    ![0, 0, 0, 1],
    ![1, 0, 0, 0]]

def outputFactors : Fin 8 → Fin 4 → ℤ :=
  ![![0, 0, -1, 0],
    ![0, 0, 0, 1],
    ![0, 1, -1, 0],
    ![0, 1, -1, 1],
    ![0, 1, 0, 1],
    ![0, 0, 0, 1],
    ![0, 0, 0, 1],
    ![1, 0, 0, 0]]

def structureConstant (i j k : Fin 4) : ℤ :=
  if i=0 ∧ j=k ∨ j=0 ∧ i=k then 1
  else if (i,j,k)=(1,2,3) then 1
  else if (i,j,k)=(2,1,3) then -1 else 0

theorem integer_algorithm : ∀ i j k : Fin 4, structureConstant i j k =
    ∑ t, leftFactors t i * rightFactors t j * outputFactors t k := by decide +kernel

theorem cast_structure (i j k : Fin 4) : (structureConstant i j k : ℂ) = exterior i j k := by
  simp only [structureConstant,exterior]
  split <;> norm_num

def vector {n : ℕ} (a : Fin n → ℂ) : Holor ℂ [n]
  | ⟨[],h⟩ => False.elim (by cases h)
  | ⟨i::_,h⟩ => a ⟨i,(List.forall₂_cons.mp h).1⟩

def simpleHolor (a b c : Fin 4 → ℂ) : Holor ℂ [4,4,4] :=
  Holor.mul (vector a) (Holor.mul (vector b) (Holor.mul (vector c) (fun _ : HolorIndex [] => (1:ℂ))))

theorem simple_pure (a b c : Fin 4 → ℂ) : Holor.CPRankMax1 (simpleHolor a b c) :=
  .cons _ _ (.cons _ _ (.cons _ _ (.nil _)))

theorem simple_entry (a b c : Fin 4 → ℂ) (i j k : Fin 4) :
    entries (simpleHolor a b c) i j k = a i*b j*c k := by
  change a i*(b j*(c k*1)) = _
  ring

def term (t : Fin 8) : Holor ℂ [4,4,4] :=
  simpleHolor (fun i => leftFactors t i) (fun j => rightFactors t j) (fun k => outputFactors t k)

def exteriorHolor : Holor ℂ [4,4,4] := ∑ t, term t

theorem exterior_entries (i j k : Fin 4) : entries exteriorHolor i j k = exterior i j k := by
  calc
    _ = ∑ t, entries (term t) i j k := by
      exact Finset.sum_apply (pushIndex i (pushIndex j (oneIndex k))) Finset.univ
        (fun t => (term t : HolorIndex [4,4,4] → ℂ))
    _ = ∑ t, (leftFactors t i:ℂ) * rightFactors t j * outputFactors t k :=
      Finset.sum_congr rfl (fun _ _ => simple_entry ..)
    _ = (structureConstant i j k : ℂ) := by exact_mod_cast (integer_algorithm i j k).symm
    _ = _ := cast_structure i j k

theorem exterior_upper : exteriorHolor.cprank ≤ 8 := by
  classical
  unfold Holor.cprank
  apply Nat.find_min'
  simpa [exteriorHolor] using Holor.cprankMax_sum Finset.univ term
    (fun t _ => Holor.cprankMax_1 (simple_pure _ _ _))

#print axioms Arxiv.«0805.3777».ExteriorRank.integer_algorithm
#print axioms Arxiv.«0805.3777».ExteriorRank.exterior_entries
#print axioms Arxiv.«0805.3777».ExteriorRank.exterior_upper

end Arxiv.«0805.3777».ExteriorRank
