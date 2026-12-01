import Green51PhysicalTraceConstraints
import Green51PuncturedTraceMoments
import Green51SampledCubicRelationUnion

/-! # finite coverage bounds for random leading terms and shears in both field parities -/

open scoped Pointwise

open Finset Green51FibreBalance Green51RandomFrobeniusShears Green51EvenRelationCovers
open Green51PowerSubspaceCovers Green51PowerOrbitOptima
open scoped Classical

namespace Green51RandomCubicWindow

variable {I K : Type*} [Fintype I] [Field K] [CharP K 2] [Algebra F K] [Fintype K]

theorem normalized_trace (p : K×K) (w : I → Kˣ×K) (i : I) :
    traceValue p (sampleCoordinates w i) =
    Algebra.trace F K (((w i).2/((w i).1:K))*p.1 + p.2/((w i).1:K)) := by
  change Algebra.trace F K (p.1*((w i).2/((w i).1:K)) + p.2*(((w i).1⁻¹:Kˣ):K)) = _
  congr 1
  simp only [Units.val_inv_eq_inv_val,div_eq_mul_inv]
  ring

noncomputable def cells (K : Type*) [Field K] [Fintype K] (j : ℕ) : Finset (K×K) :=
  (orbit K j) ×ˢ univ

private theorem survivor_iff {X A : Type*} (D : Finset X) (C : X → Finset A) (b : A) :
    survivors D C b ≠ 0 ↔ ∃ p ∈ D,b ∈ C p := by
  classical
  rw [←Nat.pos_iff_ne_zero,survivors,Finset.card_pos]
  simp only [Finset.Nonempty,mem_filter,exists_prop]

theorem cover_count {m : ℕ} (hm : 2 ≤ m) (dim : Fintype.card K=2^m)
    (z : I → K) (e : ℕ) :
    (allCovers z e).card = (univ.filter (fun w : I → Kˣ×K =>
      survivors (cells K (2^(e+m)-3)) (fun p => event I p (-(Algebra.trace F K 1+1))) w=0)).card := by
  classical
  let E := fun p : K×K => event I p (-(Algebra.trace F K 1+1))
  let j := 2^(e+m)-3
  apply card_equiv sampleCoordinates
  intro w
  have distinct : (survivors (cells K j) E (sampleCoordinates w) ≠ 0) ↔
      ∃ s∈orbit K j,∃ y : K,∀ i,Algebra.trace F K (((w i).2/((w i).1:K))*s+y/((w i).1:K)) =
        -(Algebra.trace F K 1+1) := by
    rw [survivor_iff]
    constructor
    · rintro ⟨⟨s,y⟩,cell,pass⟩
      obtain ⟨present,_⟩ := mem_product.mp cell
      refine ⟨s,present,y,fun i => ?_⟩
      have h := ((Fintype.mem_piFinset.mp pass) i)
      simpa only [normalized_trace] using (mem_filter.mp h).2
    · rintro ⟨s,ins,y,test⟩
      refine ⟨(s,y),mem_product.mpr ⟨ins,mem_univ _⟩,Fintype.mem_piFinset.mpr ?_⟩
      intro i
      exact mem_filter.mpr ⟨mem_univ _,(normalized_trace (s,y) w i).trans (test i)⟩
  have miss := omission hm dim (fun i => ((w i).1:K)) (fun i => (w i).2) z (fun i => (w i).1.ne_zero) e
  change w ∈ univ.filter (fun v : I → Kˣ×K => Covers (fun i => ((v i).1:K)) (fun i => (v i).2) z e) ↔ _
  simp only [mem_filter,mem_univ,true_and]
  exact not_iff_not.mp (miss.trans distinct.symm)

theorem original {m : ℕ} (hm : 2 ≤ m) (dim : Fintype.card K=2^m) (z : I → K) (e : ℕ) :
    let p := ((allCovers z e).card:ℚ)/Fintype.card (I → Kˣ×K)
    let μ := ((orbit K (2^(e+m)-3)).card:ℚ)*Fintype.card K*(1/2:ℚ)^Fintype.card I
    1-μ ≤ p ∧ p*(1+μ) ≤ 1 := by
  let j := 2^(e+m)-3
  have one : (1:K)∈orbit K j := mem_image.mpr ⟨(1:Kˣ),mem_univ _,by simp⟩
  have live : (cells K j).Nonempty := ⟨(1,0),mem_product.mpr ⟨one,mem_univ _⟩⟩
  have nz (p : K×K) (hp : p∈cells K j) : p.1≠0 := by
    obtain ⟨h,_,e'⟩ := mem_image.mp (mem_product.mp hp).1
    exact e' ▸ pow_ne_zero _ h.ne_zero
  have test := empty_probability I (cells K j) live nz (-(Algebra.trace F K 1+1))
  rw [cover_count hm dim z e]
  simpa [cells,j] using test

end Green51RandomCubicWindow

#print axioms Green51RandomCubicWindow.normalized_trace
#print axioms Green51RandomCubicWindow.cover_count
#print axioms Green51RandomCubicWindow.original
