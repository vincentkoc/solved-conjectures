import MargulisShortRepresentatives

/-! Quantitative local finiteness of the coordinate-product spectrum. -/

open Matrix Set Finset
open scoped BigOperators MatrixGroups

namespace Margulis.ProductMinimum

def boundedProducts {n : ℕ} (g : SL(n,ℝ)) (B : ℝ) : Set ℝ :=
  {u | ∃ z : Fin n → ℤ, z ≠ 0 ∧ productValue g z = u ∧ u ≤ B}

private theorem box_count {n : ℕ} (M : ℕ) :
    (Fintype.piFinset (fun _ : Fin n => Finset.Icc (-(M:ℤ)) M)).card = (2*M+1)^n := by
  rw [Fintype.card_piFinset_const,Int.card_Icc]
  have e : ((M:ℤ) + 1 - -M).toNat = 2*M+1 := by omega
  rw [e]

theorem spectrum_count {n : ℕ} (hn : 0 < n) (g : SL(n,ℝ))
    (compact : IsCompact (closure (MulAction.orbit (SpecialLinearGroup.diagonalSubgroup (Fin n) ℝ)
      (QuotientGroup.mk g : SL(n,ℝ) ⧸ intLattice n))))
    (closed : IsClosed (MulAction.orbit (SpecialLinearGroup.diagonalSubgroup (Fin n) ℝ)
      (QuotientGroup.mk g : SL(n,ℝ) ⧸ intLattice n))) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 1 ≤ B →
      (boundedProducts g B).Finite ∧ ((boundedProducts g B).ncard : ℝ) ≤ C*B := by
  classical
  obtain ⟨N,rep⟩ := short_representatives hn g compact closed
  refine ⟨(2*(N:ℝ)+1)^n,by positivity,fun B hB => ?_⟩
  let R := B ^ ((n:ℝ)⁻¹)
  have hR : 1 ≤ R := Real.one_le_rpow hB (by positivity)
  have powR : R ^ n = B := Real.rpow_inv_natCast_pow (by linarith) hn.ne'
  let M := ⌊(N:ℝ)*R⌋₊
  let box := Fintype.piFinset (fun _ : Fin n => Finset.Icc (-(M:ℤ)) M)
  let vals := box.image (productValue g)
  have covered : boundedProducts g B ⊆ vals := by
    rintro u ⟨z,hz,rfl,le⟩
    obtain ⟨A,r,_,eq,hr,power,coords⟩ := rep z hz
    apply Finset.mem_image.mpr
    refine ⟨A.val *ᵥ z,?_,eq⟩
    apply Fintype.mem_piFinset.mpr
    intro i
    have rR : r ≤ R := le_of_pow_le_pow_left₀ hn.ne' (by linarith) (power.trans_le (powR ▸ le))
    have b := (coords i).trans (mul_le_mul_of_nonneg_left rR (Nat.cast_nonneg N))
    have coercionBound : ((|(A.val *ᵥ z) i|.toNat : ℕ) : ℝ) ≤ (N:ℝ)*R := by
      have eq : ((|(A.val *ᵥ z) i|.toNat : ℕ) : ℤ) = |(A.val *ᵥ z) i| := Int.toNat_of_nonneg (abs_nonneg _)
      have eqR := congrArg (fun v : ℤ => (v:ℝ)) eq
      simp only [Int.cast_natCast,Int.cast_abs] at eqR
      rwa [eqR]
    have bd : |(A.val *ᵥ z) i| ≤ (M:ℤ) := by
      have fl : |(A.val *ᵥ z) i|.toNat ≤ M := Nat.le_floor coercionBound
      omega
    exact Finset.mem_Icc.mpr (abs_le.mp bd)
  have cnt := Set.ncard_le_ncard covered vals.finite_toSet
  rw [Set.ncard_coe_finset] at cnt
  have nc := cnt.trans (Finset.card_image_le (f := productValue g) (s := box))
  rw [show box.card = (2*M+1)^n from box_count M] at nc
  refine ⟨vals.finite_toSet.subset covered,?_⟩
  have ncR : ((boundedProducts g B).ncard:ℝ) ≤ (2*(M:ℝ)+1)^n := by exact_mod_cast nc
  have mR : (M:ℝ) ≤ N*R := Nat.floor_le (by positivity)
  calc
    _ ≤ (2*(M:ℝ)+1)^n := ncR
    _ ≤ ((2*(N:ℝ)+1)*R)^n := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ = _ := by rw [mul_pow,powR]

theorem spectrum_locally_finite {n : ℕ} (hn : 0 < n) (g : SL(n,ℝ))
    (compact : IsCompact (closure (MulAction.orbit (SpecialLinearGroup.diagonalSubgroup (Fin n) ℝ)
      (QuotientGroup.mk g : SL(n,ℝ) ⧸ intLattice n))))
    (closed : IsClosed (MulAction.orbit (SpecialLinearGroup.diagonalSubgroup (Fin n) ℝ)
      (QuotientGroup.mk g : SL(n,ℝ) ⧸ intLattice n))) (B : ℝ) : (boundedProducts g B).Finite := by
  obtain ⟨C,_,h⟩ := spectrum_count hn g compact closed
  apply (h (max 1 B) (le_max_left ..)).1.subset
  rintro u ⟨z,hz,eq,le⟩
  exact ⟨z,hz,eq,le.trans (le_max_right ..)⟩

theorem attained_product_minimum {n : ℕ} (hn : 0 < n) (g : SL(n,ℝ))
    (compact : IsCompact (closure (MulAction.orbit (SpecialLinearGroup.diagonalSubgroup (Fin n) ℝ)
      (QuotientGroup.mk g : SL(n,ℝ) ⧸ intLattice n))))
    (closed : IsClosed (MulAction.orbit (SpecialLinearGroup.diagonalSubgroup (Fin n) ℝ)
      (QuotientGroup.mk g : SL(n,ℝ) ⧸ intLattice n))) :
    ∃ z : Fin n → ℤ, z ≠ 0 ∧ 0 < productValue g z ∧
      ∀ t : Fin n → ℤ, t ≠ 0 → productValue g z ≤ productValue g t := by
  classical
  let z₀ : Fin n → ℤ := fun _ => 1
  have nz : z₀ ≠ 0 := fun h => by have e := congrFun h ⟨0,hn⟩; norm_num [z₀] at e
  let B := productValue g z₀
  have fin := spectrum_locally_finite hn g compact closed B
  have inS : B ∈ fin.toFinset := fin.mem_toFinset.mpr ⟨z₀,nz,rfl,le_rfl⟩
  have ne : fin.toFinset.Nonempty := ⟨B,inS⟩
  let m := fin.toFinset.min' ne
  obtain ⟨z,hz,eq,b⟩ := fin.mem_toFinset.mp (fin.toFinset.min'_mem ne)
  obtain ⟨δ,hδ,gap⟩ := product_gap hn g compact
  refine ⟨z,hz,hδ.trans_le (gap z hz),fun t ht => ?_⟩
  rw [eq]
  by_cases h : productValue g t ≤ B
  · exact fin.toFinset.min'_le _ (fin.mem_toFinset.mpr ⟨t,ht,rfl,h⟩)
  · exact b.trans (le_of_not_ge h)

#print axioms Margulis.ProductMinimum.attained_product_minimum
#print axioms Margulis.ProductMinimum.spectrum_count
#print axioms Margulis.ProductMinimum.spectrum_locally_finite

end Margulis.ProductMinimum
