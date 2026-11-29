import Green33HyperbolaOutliers
import Green33ApproximateCovers

/-! Discrete logarithms identify the hyperbola product labels with cyclic strict sums. -/

open Finset Green33StrictReduction Green33ApproximateCovers
open scoped Classical

namespace Green33Hyperbola

variable (N : ℕ+) [Fact (N.val+1).Prime]

abbrev PrimeField := ZMod (N.val+1)

noncomputable def logarithmChart : ZMod N ≃+ Additive (PrimeField N)ˣ :=
  addEquivOfAddCyclicCardEq (by
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,ZMod.card,
      Fintype.card_congr (Additive.toMul : Additive (PrimeField N)ˣ ≃ (PrimeField N)ˣ),
      ZMod.card_units]
    omega)

noncomputable def parameter : ZMod N ≃ (PrimeField N)ˣ :=
  (logarithmChart N).toEquiv.trans Additive.toMul

theorem parameter_add (a b : ZMod N) :
    parameter N (a+b) = parameter N a * parameter N b :=
  (logarithmChart N).map_add a b

/-- Finite geometric construction from an exact strict cyclic seed. -/
theorem strict_plane (A : Finset (ZMod N)) (full : StrictCover A) :
    ∃ P : Finset (PrimeField N × PrimeField N), AllDirections P ∧
      A.card ≤ P.card ∧ P.card ≤ A.card+1 ∧ (outliers P).card ≤ 1 := by
  classical
  let S := A.map (parameter N).toEmbedding
  have H (t : (PrimeField N)ˣ) : ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ x*y=t := by
    obtain ⟨a,ha,b,hb,hn,hs⟩ := full ((parameter N).symm t)
    refine ⟨_,mem_map.mpr ⟨a,ha,rfl⟩,_,mem_map.mpr ⟨b,hb,rfl⟩,
      fun e => hn ((parameter N).injective e),?_⟩
    change parameter N a * parameter N b=t
    rw [← parameter_add,hs,Equiv.apply_symm_apply]
  obtain ⟨P,hP,sub,sz,out⟩ := one_corner S H
  let _ : DecidableEq (PrimeField N) := Classical.decEq _
  have lower := card_le_card sub
  rw [card_image_of_injective _ point_injective] at lower
  exact ⟨P,hP,by simpa [S] using lower,by simpa [S] using sz,out⟩

/-- A cyclic seed obtained by retaining exactly the points on the hyperbola. -/
noncomputable def cyclicPart (P : Finset (PrimeField N × PrimeField N)) : Finset (ZMod N) :=
  (chart P).map (parameter N).symm.toEmbedding

theorem cyclic_part_budget (P : Finset (PrimeField N × PrimeField N)) :
    (cyclicPart N P).card + (outliers P).card = P.card ∧
    (strictSums (cyclicPart N P))ᶜ.card ≤ (missingSlopes P).card + (outliers P).card*P.card := by
  classical
  refine ⟨by simpa [cyclicPart] using chart_balance P,?_⟩
  have mem {a : ZMod N} : a ∈ cyclicPart N P ↔ parameter N a ∈ chart P := by
    simp [cyclicPart]
  have iff (z : ZMod N) : z ∈ strictSums (cyclicPart N P) ↔
      ∃ x ∈ chart P, ∃ y ∈ chart P, x ≠ y ∧ x*y=parameter N z := by
    rw [mem_strictSums]
    constructor
    · rintro ⟨a,ha,b,hb,hn,rfl⟩
      exact ⟨_,mem.mp ha,_,mem.mp hb,fun e => hn ((parameter N).injective e),
        (parameter_add N a b).symm⟩
    · rintro ⟨x,hx,y,hy,hn,h⟩
      obtain ⟨a,rfl⟩ := (parameter N).surjective x
      obtain ⟨b,rfl⟩ := (parameter N).surjective y
      exact ⟨a,mem.mpr hx,b,mem.mpr hy,fun e => hn (congrArg _ e),
        (parameter N).injective ((parameter_add N a b).trans h)⟩
  have eq : (strictSums (cyclicPart N P))ᶜ.map (parameter N).toEmbedding =
      missingProducts (chart P) := by
    ext t
    obtain ⟨z,rfl⟩ := (parameter N).surjective t
    simp [missingProducts,iff]
  have sz := congrArg card eq
  rw [card_map] at sz
  exact sz.trans_le (missing_products_le P)

end Green33Hyperbola

#print axioms Green33Hyperbola.parameter_add
#print axioms Green33Hyperbola.strict_plane
#print axioms Green33Hyperbola.cyclic_part_budget
