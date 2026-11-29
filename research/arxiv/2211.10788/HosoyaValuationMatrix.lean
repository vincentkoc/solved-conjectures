import Mathlib

/-! Strict row dominance gives a nonzero determinant over the integers.
The adjugate clears the denominators of the valuation coordinates. -/
namespace Arxiv.«2211.10788».WindowValuations
open Finset Matrix
open scoped Matrix

theorem dominant_det {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ι → ℕ)
    (dom : ∀ i, ∑ j∈univ.erase i,v i j < v i i) :
    (Matrix.of (fun i j => (v i j:ℤ))).det≠0 := by
  let A := Matrix.of (fun i j => (v i j:ℤ))
  let f := Int.castRingHom ℝ
  have h : (A.map f).det≠0 := by
    apply det_ne_zero_of_sum_row_lt_diag
    intro i
    simp only [Matrix.map_apply,A,Matrix.of_apply,f,Int.coe_castRingHom,Int.cast_natCast,
      Real.norm_natCast]
    exact_mod_cast dom i
  intro eq
  apply h
  exact (f.map_det A).symm.trans (by change f (Matrix.of (fun i j => (v i j:ℤ))).det=0;rw [eq,map_zero])

theorem divides_coordinates {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (e : ι → ℤ) (k : ℤ) (h : ∀ i, k∣(A *ᵥ e) i) :
    ∀ i, k∣A.det*e i := by
  intro i
  have dv : k∣(A.adjugate *ᵥ (A *ᵥ e)) i := by
    apply Finset.dvd_sum
    intro j _
    exact dvd_mul_of_dvd_right (h j) _
  rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec] at dv
  exact dv

/-- A height bound suffices to identify a whole range of exponents coprime
to every determinant that can arise in a fixed window. -/
theorem det_height {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ι → ℕ)
    {B : ℕ} (cap : ∀ i j, v i j≤B) :
    (Matrix.of (fun i j => (v i j:ℤ))).det.natAbs ≤
      (Fintype.card ι).factorial*B^(Fintype.card ι) := by
  classical
  rw [Matrix.det_apply]
  apply (Int.natAbs_sum_le _ _).trans
  have term (σ : Equiv.Perm ι) : (Equiv.Perm.sign σ •
      ∏ j, (v (σ j) j:ℤ)).natAbs≤B^(Fintype.card ι) := by
    rw [Units.smul_def,zsmul_eq_mul,Int.natAbs_mul]
    simp only [Int.cast_id,Int.units_natAbs,one_mul]
    have eq : (∏ j, (v (σ j) j:ℤ))=((∏ j,v (σ j) j:ℕ):ℤ) := by push_cast;rfl
    rw [eq,Int.natAbs_natCast]
    simpa using (prod_le_prod' (s:=univ) (fun j _ => cap (σ j) j))
  exact (sum_le_sum (s:=univ) (fun σ _ => term σ)).trans_eq (by simp [Fintype.card_perm])

#print axioms det_height

#print axioms dominant_det
#print axioms divides_coordinates
end Arxiv.«2211.10788».WindowValuations
