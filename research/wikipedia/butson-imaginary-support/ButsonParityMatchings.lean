import ButsonPuncturedMinors
import Mathlib.Data.Fin.Embedding

/-! Deleting any two rows and columns gives an odd number of parity-supported matchings. -/

set_option pp.fullNames true

open Finset Matrix
namespace ButsonHadamardMatrix.ImaginarySupport

noncomputable def crossMinor {t : ℕ} (M : Matrix (Fin (t+2)) (Fin (t+2)) ℂ)
    (r c : Fin (t+2)) (s d : Fin (t+1)) : Matrix (Fin t) (Fin t) (ZMod 2) :=
  Matrix.of (fun i j => crossMask M r c (r.succAbove (s.succAbove i)) (c.succAbove (d.succAbove j)))

/-- The first deleted indices specify the dephasing. The second are arbitrary
indices in the remaining rows and columns. -/
theorem all_minors {b : ℕ} {M : Matrix (Fin (4*b+2)) (Fin (4*b+2)) ℂ}
    (hm : IsButsonHadamard 4 M) (r c : Fin (4*b+2)) (s d : Fin (4*b+1)) :
    (crossMinor M r c s d).det=1 := by
  let u := s.succAboveEmb.trans r.succAboveEmb
  let v := d.succAboveEmb.trans c.succAboveEmb
  apply punctured_determinant hm rfl r (r.succAbove s) c (c.succAbove d) (Fin.succAbove_ne _ _) u v
  · exact fun _ => Fin.succAbove_ne _ _
  · exact fun i e => Fin.succAbove_ne s i (Fin.succAbove_right_injective e)
  · intro j jc jd
    obtain ⟨p,rfl⟩ := Fin.exists_succAbove_eq jc
    have ne : p≠d := fun e => jd (congrArg c.succAbove e)
    obtain ⟨q,rfl⟩ := Fin.exists_succAbove_eq ne
    exact ⟨q,rfl⟩

noncomputable def matchings {t : ℕ} (A : Matrix (Fin t) (Fin t) (ZMod 2)) :
    Finset (Equiv.Perm (Fin t)) :=
  univ.filter (fun σ => ∀ i, A (σ i) i=1)

private theorem matching_det {t : ℕ} (A : Matrix (Fin t) (Fin t) (ZMod 2)) :
    A.det=((matchings A).card:ZMod 2) := by
  classical
  have one (σ : Equiv.Perm (Fin t)) : ((Equiv.Perm.sign σ:ℤ):ZMod 2)=1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
  have weight (σ : Equiv.Perm (Fin t)) : ∏ i, A (σ i) i = if ∀ i, A (σ i) i=1 then 1 else 0 := by
    split_ifs with h
    · simp [h]
    · push Not at h
      obtain ⟨i,ne⟩ := h
      have bit (a : ZMod 2) : a=0 ∨ a=1 := by revert a; decide
      exact prod_eq_zero (mem_univ i) ((bit _).resolve_right ne)
  rw [Matrix.det_apply']
  simp only [one,one_mul,weight,sum_boole,matchings]

/-- The binary mask is the parity of the four imaginary-entry indicators at the corners
of the rectangle with the chosen reference cell. -/
theorem odd_matchings {b : ℕ} {M : Matrix (Fin (4*b+2)) (Fin (4*b+2)) ℂ}
    (hm : IsButsonHadamard 4 M) (r c : Fin (4*b+2)) (s d : Fin (4*b+1)) :
    Odd (matchings (crossMinor M r c s d)).card := by
  apply ZMod.natCast_eq_one_iff_odd.mp
  rw [←matching_det,all_minors hm]

end ButsonHadamardMatrix.ImaginarySupport

#print axioms ButsonHadamardMatrix.ImaginarySupport.all_minors
#print axioms ButsonHadamardMatrix.ImaginarySupport.odd_matchings
