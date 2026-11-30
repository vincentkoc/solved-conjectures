import Mathlib

/-! Rank of an integral point configuration under prime reduction. -/

namespace Green74PrimeGridRankTransfer

open Module Matrix Submodule

variable {p : ℕ} [Fact p.Prime] {ι ν : Type*} [Fintype ι] [Fintype ν]

/-- A right inverse modulo a prime lifts to an integral test matrix whose
product has nonzero determinant over the reals. -/
theorem independent (A : Matrix ι ν ℤ)
    (h : LinearIndependent (ZMod p) (A.map (Int.cast : ℤ → ZMod p)).row) :
    LinearIndependent ℝ (A.map (Int.cast : ℤ → ℝ)).row := by
  classical
  let M := A.map (Int.cast : ℤ → ZMod p)
  have rk : M.rank=Fintype.card ι := h.rank_matrix
  have full : LinearMap.range M.mulVecLin = ⊤ := by
    apply eq_top_of_finrank_eq
    simpa only [Matrix.rank,finrank_fintype_fun_eq_card] using rk
  obtain ⟨B,inv⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp
    (LinearMap.range_eq_top.mp full)
  let C : Matrix ν ι ℤ := B.map fun x => (x.val : ℤ)
  have modC : C.map (Int.cast : ℤ → ZMod p) = B := by
    ext i j
    simp [C]
  have cast_mul (R : Type) [CommRing R] :
      (A*C).map (Int.cast : ℤ → R) = A.map (Int.cast : ℤ → R)*C.map (Int.cast : ℤ → R) := by
    ext i j
    simp [Matrix.mul_apply]
  have nonzero : (A*C).det ≠ 0 := by
    intro zero
    have e := Int.cast_det (R := ZMod p) (A*C)
    rw [zero,Int.cast_zero,cast_mul (ZMod p),modC,
      inv,Matrix.det_one] at e
    exact zero_ne_one e
  have real_det : ((A*C).map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
    rw [← Int.cast_det]
    exact_mod_cast nonzero
  have fall := Matrix.rank_mul_le_left (A.map (Int.cast : ℤ → ℝ)) (C.map (Int.cast : ℤ → ℝ))
  rw [← cast_mul ℝ,Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr real_det))] at fall
  apply linearIndependent_iff_card_le_finrank_span.mpr
  simpa only [Set.finrank,Matrix.rank_eq_finrank_span_row] using fall

omit [Fintype ι] in
/-- The real span bounds the prime-field span for any finite family of integral
vectors, including after taking differences from a common anchor. -/
theorem dimension (X : ι → ν → ℤ) :
    finrank (ZMod p) (span (ZMod p) (Set.range fun i j => (X i j : ZMod p))) ≤
      finrank ℝ (span ℝ (Set.range fun i j => (X i j : ℝ))) := by
  classical
  let S := Set.range fun i j => (X i j : ZMod p)
  obtain ⟨g,hs,_,ind⟩ := exists_fun_fin_finrank_span_eq (ZMod p) S
  choose f hf using hs
  let A := Matrix.of fun i j => X (f i) j
  have rows : (A.map (Int.cast : ℤ → ZMod p)).row=g := by
    funext i j
    exact congrFun (hf i) j
  have test := independent A (rows ▸ ind)
  have size := finrank_span_eq_card test
  have sub : span ℝ (Set.range (A.map (Int.cast : ℤ → ℝ)).row) ≤
      span ℝ (Set.range fun i j => (X i j : ℝ)) :=
    span_mono (by rintro _ ⟨i,rfl⟩; exact ⟨f i,rfl⟩)
  rw [Fintype.card_fin] at size
  exact size ▸ Submodule.finrank_mono sub

end Green74PrimeGridRankTransfer

#print axioms Green74PrimeGridRankTransfer.independent
#print axioms Green74PrimeGridRankTransfer.dimension
