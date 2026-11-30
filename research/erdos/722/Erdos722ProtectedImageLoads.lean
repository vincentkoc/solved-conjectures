import Erdos722ProtectedPermutationEvents

/-! Point-degree and cardinality bounds for conditioning on a bipartite table
of forbidden block images. Each marked pair uses at most two blocks of support. -/
namespace Erdos722.ResilientOrbits
open Finset Equiv CriticalOrbitPacking
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

def degreeAt (D : Finset (Finset X)) (x : X) := (D.filter (fun A => x∈A)).card

def touching (D : Finset (Finset X)) (U : Finset X) := D.filter (fun A => ¬Disjoint U A)

omit [Fintype X] in
theorem touching_bound (D : Finset (Finset X)) (U : Finset X) {d : ℕ}
    (deg : ∀ x,degreeAt D x≤d) : (touching D U).card≤U.card*d := by
  have sub : touching D U⊆U.biUnion (fun x => D.filter (fun A => x∈A)) := by
    intro A hA
    obtain ⟨ha,hit⟩ := mem_filter.mp hA
    obtain ⟨x,hx,h₁⟩ := Finset.not_disjoint_iff.mp hit
    exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨ha,h₁⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le.trans (by
    simpa [degreeAt] using sum_le_sum (s:=U) (f:=fun x => degreeAt D x) (g:=fun _ => d) (fun x _ => deg x)))

abbrev imagePairs (D F : Finset (Finset X)) := ↥(D ×ˢ F)
def twin (A : Finset X) : Mark X := (A,A)
def source (D F : Finset (Finset X)) (i : imagePairs D F) := twin i.val.1
def target (D F : Finset (Finset X)) (i : imagePairs D F) := twin i.val.2

theorem twin_cost {A : Finset X} {k : ℕ} (size : A.card=k) :
    cost (twin A)=((Fintype.card X).choose k : ℝ)⁻¹ := by
  simp [cost,twin,orbitSize,size]

omit [Fintype X] in
theorem neighbour_count (D F : Finset (Finset X)) (a b : Mark X) {d e l : ℕ}
    (dD : ∀ x,degreeAt D x≤d) (dF : ∀ x,degreeAt F x≤e)
    (sa : (support a).card≤l) (sb : (support b).card≤l) :
    (neighbours (source D F) (target D F) a b).card≤l*d*F.card+D.card*(l*e) := by
  classical
  let T := neighbours (source D F) (target D F) a b
  have sub : T.image Subtype.val⊆(touching D (support a) ×ˢ F) ∪ (D ×ˢ touching F (support b)) := by
    intro i hi
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    obtain ⟨du,fu⟩ := mem_product.mp u.property
    have hit := (mem_filter.mp hu).2
    rcases hit with ha|hb
    · exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨du,by simpa [source,support,twin] using ha⟩,fu⟩)
    · exact mem_union_right _ (mem_product.mpr ⟨du,mem_filter.mpr ⟨fu,by simpa [target,support,twin] using hb⟩⟩)
  have h := (card_le_card sub).trans (card_union_le ..)
  rw [card_image_of_injective _ Subtype.val_injective,card_product,card_product] at h
  apply h.trans (Nat.add_le_add _ _)
  · exact Nat.mul_le_mul_right _ ((touching_bound D _ dD).trans (Nat.mul_le_mul_right d sa))
  · exact Nat.mul_le_mul_left _ ((touching_bound F _ dF).trans (Nat.mul_le_mul_right e sb))

theorem neighbour_charge (D F : Finset (Finset X)) {k d e l : ℕ} (a b : Mark X)
    (uD : ∀ A∈D,A.card=k) (dD : ∀ x,degreeAt D x≤d) (dF : ∀ x,degreeAt F x≤e)
    (sa : (support a).card≤l) (sb : (support b).card≤l) :
    (∑ i∈neighbours (source D F) (target D F) a b,2*cost (source D F i))
      ≤ (l*d*F.card+D.card*(l*e):ℕ)*(2/((Fintype.card X).choose k : ℝ)) := by
  have w (i : imagePairs D F) : cost (source D F i)=((Fintype.card X).choose k : ℝ)⁻¹ :=
    twin_cost (uD _ (mem_product.mp i.property).1)
  simp only [w,sum_const,nsmul_eq_mul]
  rw [div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast neighbour_count D F a b dD dF sa sb

#print axioms touching_bound
#print axioms twin_cost
#print axioms neighbour_count
#print axioms neighbour_charge
end
end Erdos722.ResilientOrbits
