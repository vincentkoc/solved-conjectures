import Green51PrescribedCubicFutureWords
import Green51SparseOrbitLabelLaw

/-! # One prescribed leading coefficient realizes every residual label subset -/

open scoped Pointwise

open Finset Green51FibreBalance Green51SparseOrbitCounts Green51LabelledOmissions Green51LabelledCoverPaths
open Green51RandomCubicWindow Green51PowerOrbitOptima
open scoped Classical Pointwise

namespace Green51AdaptiveShearRepair

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

theorem prescribe_traces (H : Finset K) (S : Finset (K×K)) (sub : S⊆H ×ˢ univ)
    (good : ¬weakProjection H univ S) (a : Kˣ) (g : K×K → F) :
    ∃ b : K,∀ p∈S,Algebra.trace F K ((b/(a:K))*p.1+p.2/(a:K))=g p := by
  let x := listing S
  let s := Prod.fst ∘ x
  let c := fun i => Algebra.trace F K ((x i).2/(a:K))
  let v := g ∘ x
  let Q := univ.filter (fun b => ∀ i,Algebra.trace F K (b*s i)+c i=v i)
  have size : Q.card*2^S.card=Fintype.card K := shifted_row_count s (listing_rank H univ S sub good) c v
  have pos : 0<Q.card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,zero_mul] at size
    exact Fintype.card_ne_zero size.symm
  obtain ⟨b,hb⟩ := card_pos.mp pos
  refine ⟨b*(a:K),?_⟩
  intro p hp
  obtain ⟨i,rfl⟩ := (tuple_mem _ _).mp ((listing_set S).symm ▸ hp)
  rw [mul_div_cancel_right₀ _ a.ne_zero,map_add]
  exact (mem_filter.mp hb).2 i

theorem prescribe_remaining (H : Finset K) (S T : Finset (K×K)) (sub : S⊆H ×ˢ univ)
    (good : ¬weakProjection H univ S) (target : T ⊆ S) (w : F) (a : Kˣ) :
    ∃ b : K,S.filter (fun p => Algebra.trace F K ((b/(a:K))*p.1+p.2/(a:K))=w) = T := by
  classical
  let g := fun p => if p∈T then w else w+1
  obtain ⟨b,hb⟩ := prescribe_traces H S sub good a g
  refine ⟨b,?_⟩
  ext p
  by_cases h : p∈S
  · simp only [mem_filter,h,true_and,hb p h,g]
    by_cases keep : p∈T <;> simp [keep]
  · have : p∉T := fun hp => h (target hp)
    simp [h,this]

end Green51AdaptiveShearRepair

#print axioms Green51AdaptiveShearRepair.prescribe_traces
#print axioms Green51AdaptiveShearRepair.prescribe_remaining
