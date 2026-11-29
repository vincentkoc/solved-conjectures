import Green33UniformProfileCriterion
import Green33CycleSupportOptimum

/-! On a strict cyclic seed the ordered quotient rows give the exact
uniform-profile criterion. Its positive case also gives the optimum for
supported ordinary and strict lifts. -/
namespace Green33ForcedCycles
open Finset Filter Green33ForcedLift Green33StrictReduction Green33CycleProfiles
open scoped Pointwise
variable {M : ℕ+} {I : Type*} [Fintype I] [DecidableEq I]

def sumRows (label : I → ZMod M) (z : ZMod M) : Finset (I × I) :=
  univ.filter fun p => label p.1+label p.2=z

omit [DecidableEq I] in
theorem strict_rows (S : Finset (ZMod M)) (strict : StrictCover S)
    (label : I → ZMod M) (onto : ∀ a∈S,∃ i,label i=a) :
    ∀ z, ∃ a b, a≠b ∧ (a,b)∈sumRows label z ∧ (b,a)∈sumRows label z := by
  intro z
  obtain ⟨u,hu,v,hv,ne,hit⟩ := strict z
  obtain ⟨a,rfl⟩ := onto u hu
  obtain ⟨b,rfl⟩ := onto v hv
  refine ⟨a,b,fun e=>ne (congrArg label e),mem_filter.mpr ⟨mem_univ _,hit⟩,?_⟩
  exact mem_filter.mpr ⟨mem_univ _,(add_comm _ _).trans hit⟩

theorem edge_forces_pair (S : Finset (ZMod M)) (label : I → ZMod M)
    (onto : ∀ a∈S,∃ i,label i=a) {i j : I} (edge : Edge (sumRows label) i j) :
    forced S (label i) (label j) := by
  obtain ⟨_,z,row⟩ := edge
  have hit : label i+label j=z := by
    have h : (i,j) ∈ sumRows label z := by rw [row]; exact mem_insert_self ..
    exact (mem_filter.mp h).2
  intro a ha b hb eq
  obtain ⟨u,rfl⟩ := onto a ha
  obtain ⟨v,rfl⟩ := onto b hb
  have uv : (u,v)∈sumRows label z := mem_filter.mpr ⟨mem_univ _,eq.trans hit⟩
  rw [row,mem_insert,mem_singleton] at uv
  rcases uv with e|e
  · exact Or.inl ⟨congrArg label (congrArg Prod.fst e),congrArg label (congrArg Prod.snd e)⟩
  exact Or.inr ⟨congrArg label (congrArg Prod.fst e),congrArg label (congrArg Prod.snd e)⟩

theorem sharp_for_uniform_minimum (S : Finset (ZMod M)) (strict : StrictCover S)
    (label : I → ZMod M) (inj : Function.Injective label) (onto : ∀ a∈S,∃ i,label i=a)
    (size : Fintype.card I=S.card)
    (minimum : ∀ w:I→ℝ, Feasible (sumRows label) w → (Fintype.card I:ℝ) ≤ ∑ i,w i) :
    (∀ (P:ℕ+) (B:Finset (ZMod (M*P))), B+B=univ → (∀ b∈B,reduction M P b∈S) →
      (S.card:ℝ)/Real.sqrt M ≤ B.card/Real.sqrt (M*P:ℕ+)) ∧
    ∀ ε:ℝ,0<ε → ∀ᶠ P:ℕ+ in atTop, ∃ B:Finset (ZMod (M*P)), StrictCover B ∧
      (∀ b∈B,reduction M P b∈S) ∧ |(B.card:ℝ)/Real.sqrt (M*P:ℕ+)-S.card/Real.sqrt M|<ε := by
  obtain ⟨σ,edges⟩ := (optimum_iff_cycles (strict_rows S strict label onto)).mp minimum
  have rows (i:I) := edge_forces_pair S label onto (edges i)
  exact ⟨fun _ B => supported_lower S label inj size σ rows B,supported_optimum S strict label inj size σ rows⟩

#print axioms strict_rows
#print axioms edge_forces_pair
#print axioms sharp_for_uniform_minimum
end Green33ForcedCycles
