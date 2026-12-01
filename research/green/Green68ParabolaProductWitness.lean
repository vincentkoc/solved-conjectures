import Green68MonicGraphFactors
import Green68SeparatedSecantGraphs

/-! Products of the branch equations give explicit witnesses for every degree budget. -/
namespace Green68ParabolaProductWitness
open Finset MvPolynomial Green68MonicGraphFactors Green68SeparatedSecantGraphs Green68ShearedParabolaChords

noncomputable def witness (p M r : ℕ) [Fact p.Prime] : Plane (ZMod p) :=
  ∏ i ∈ range r, equation ((2*M*i:ℕ):ZMod p)

theorem witness_nonzero (p M r : ℕ) [Fact p.Prime] : witness p M r ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _ zero
  have h := equation_degree ((2*M*i:ℕ):ZMod p)
  rw [zero] at h
  simp at h

theorem witness_degree (p M r : ℕ) [Fact p.Prime] : (witness p M r).totalDegree=2*r := by
  induction r with
  | zero => simp [witness]
  | succ r ih =>
    have nz : equation ((2*M*r:ℕ):ZMod p) ≠ 0 := by
      intro zero
      have h := equation_degree ((2*M*r:ℕ):ZMod p)
      rw [zero] at h
      simp at h
    change (∏ i ∈ range (r+1), equation ((2*M*i:ℕ):ZMod p)).totalDegree=_
    rw [prod_range_succ]
    change (witness p M r * equation ((2*M*r:ℕ):ZMod p)).totalDegree=_
    rw [totalDegree_mul_of_isDomain (witness_nonzero p M r) nz,equation_degree]
    omega

theorem vanishes {p M r i x : ℕ} [Fact p.Prime] (hi : i < r) :
    eval (point p M i x) (witness p M r)=0 := by
  rw [witness,map_prod]
  apply prod_eq_zero (mem_range.mpr hi)
  simp [point,ordinate,equation]

theorem upper_bound {p M s r : ℕ} [Fact p.Prime] (rs : r ≤ s) :
    Green68.numOffCurve (witness p M r) (graph p M s) ≤ (s-r)*M := by
  let I := range s \ range r
  have sub : (graph p M s).filter (fun a => eval a (witness p M r) ≠ 0) ⊆
      I.biUnion fun i => (Icc 1 M).image (point p M i) := by
    intro P hP
    obtain ⟨mem,nz⟩ := mem_filter.mp hP
    obtain ⟨i,hi,x,hx,rfl⟩ := on_graph mem
    exact mem_biUnion.mpr ⟨i,mem_sdiff.mpr ⟨mem_range.mpr hi,
      fun hr => nz (vanishes (mem_range.mp hr))⟩,mem_image.mpr ⟨x,hx,rfl⟩⟩
  have ic : I.card=s-r := by
    exact (card_sdiff_of_subset (range_mono rs)).trans (by simp)
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  calc ∑ i ∈ I, ((Icc 1 M).image (point p M i)).card ≤ ∑ _i ∈ I, (Icc 1 M).card :=
         sum_le_sum (fun _ _ => card_image_le)
       _ = (s-r)*M := by simp [ic,Nat.card_Icc]

#print axioms Green68ParabolaProductWitness.witness
#print axioms Green68ParabolaProductWitness.witness_nonzero
#print axioms Green68ParabolaProductWitness.witness_degree
#print axioms Green68ParabolaProductWitness.vanishes
#print axioms Green68ParabolaProductWitness.upper_bound
end Green68ParabolaProductWitness
