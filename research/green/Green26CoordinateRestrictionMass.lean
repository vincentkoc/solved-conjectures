import Green26TernaryDifferenceWeights

/-! # Concentration of ternary difference mass on a coordinate fibre -/

open Finset Green26TernaryDifferenceWeights
open scoped Classical

namespace Green26CoordinateRestrictionMass

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- At most half the mass can lie on a graph over the other coordinates. -/
theorem graph (i : ι) (P : (ι → F) → Prop) [DecidablePred P]
    (hP : ∀ x y, P x → P y → (∀ j, j ≠ i → x j = y j) → x = y) :
    2 * (∑ x : ι → F, if P x then weight x else 0) ≤ ∑ x : ι → F, weight x := by
  classical
  let E := Equiv.funSplitAt i F
  let B (z : {j : ι // j ≠ i} → F) := ∏ j ∈ univ.erase i, digit ((E.symm (0,z)) j)
  have split (u : F) (z : {j : ι // j ≠ i} → F) :
      weight (E.symm (u,z)) = digit u * B z := by
    unfold weight
    rw [← Finset.mul_prod_erase _ _ (mem_univ i)]
    have hi : E.symm (u,z) i = u := by simp [E,Equiv.funSplitAt_symm_apply]
    rw [hi]
    congr 1
    apply prod_congr rfl
    intro j hj
    simp [E,Equiv.funSplitAt_symm_apply,(mem_erase.mp hj).1]
  have one (z : {j : ι // j ≠ i} → F) :
      (∑ u : F, if P (E.symm (u,z)) then digit u else 0) ≤ 2 := by
    by_cases h : ∃ u : F, P (E.symm (u,z))
    · obtain ⟨u,hu⟩ := h
      have hh (t : F) : P (E.symm (t,z)) ↔ t = u := by
        refine ⟨fun ht => ?_,fun htu => htu ▸ hu⟩
        have he := hP _ _ ht hu (by
          intro j hj
          simp [E,Equiv.funSplitAt_symm_apply,hj])
        exact congrArg Prod.fst (E.symm.injective he)
      simp_rw [hh]
      by_cases hu0 : u = 0 <;> simp [digit,hu0]
    · simp [not_exists.mp h]
  let left (x : ι → F) := if P x then weight x else 0
  change 2 * ∑ x, left x ≤ ∑ x, weight x
  rw [← E.symm.sum_comp left, ← E.symm.sum_comp weight]
  rw [Fintype.sum_prod_type_right,Fintype.sum_prod_type_right,Finset.mul_sum]
  apply sum_le_sum
  intro z _
  simp only [left,split,← ite_zero_mul,← Finset.sum_mul]
  have h4 : (∑ t : F, digit t) = 4 := by decide
  rw [h4]
  have hz := Nat.mul_le_mul_right (B z) (one z)
  omega

/-- Conditioning on any nonzero coordinate coefficient bounds every level set
of a linear form. -/
theorem level (L : (ι → F) →ₗ[F] F) (i : ι) (hi : L (Pi.single i 1) ≠ 0) (t : F) :
    2 * (∑ x : ι → F, if L x = t then weight x else 0) ≤ 4 ^ Fintype.card ι := by
  calc
    _ ≤ ∑ x : ι → F, weight x := ?_
    _ = _ := by convert! total (ι := ι)
  apply graph i (fun x => L x = t)
  intro x y hx hy hrest
  have hd : x-y = (x i-y i) • Pi.single i (1 : F) := by
    ext j
    by_cases h : j = i
    · subst j
      simp
    · simp [Pi.single_eq_of_ne h,hrest j h]
  have hz := congrArg L hd
  rw [map_sub,map_smul,hx,hy,sub_self,smul_eq_mul] at hz
  have hi' := (mul_eq_zero.mp hz.symm).resolve_right hi
  ext j
  by_cases h : j = i
  · simpa [h] using sub_eq_zero.mp hi'
  · exact hrest j h

end Green26CoordinateRestrictionMass

#print axioms Green26CoordinateRestrictionMass.graph

#print axioms Green26CoordinateRestrictionMass.level
