import Green53VectorTransportTrials
import Green53ProductTrialCounts

/-! # A shared direction in two small caps under different bases -/

open scoped Pointwise

open Finset Green53BasisHoles
namespace Green53PairedComplements
open scoped Classical

theorem union_trial_bound {I X : Type*} [DecidableEq X] (S : Finset I) (A : I → Finset X)
    (F : Finset X) (den bound : ℕ) (inc : F ⊆ S.biUnion A)
    (each : ∀ i∈S, (A i).card*den ≤ bound) : F.card*den ≤ S.card*bound := by
  calc
    _ ≤ (∑ i∈S,(A i).card)*den := Nat.mul_le_mul_right _ ((card_le_card inc).trans card_biUnion_le)
    _ = _ := sum_mul ..
    _ ≤ ∑ _i∈S,bound := sum_le_sum each
    _ = _ := by simp

theorem two_images {K n : ℕ} (i j : Fin K) (ne : i≠j) (u v : Cube n) (nu : u≠0) :
    (univ.filter fun b : Fin K → Frame n => b j ((b i).symm u)=v).card * (2^n-1) ≤
      Fintype.card (Fin K → Frame n) := by
  classical
  apply slice_bound j _ (2^n-1)
  intro z
  let e := Equiv.funSplitAt j (Frame n)
  let x := (z ⟨i,ne⟩).symm u
  have nx : x≠0 := fun h => nu ((z ⟨i,ne⟩).symm.map_eq_zero_iff.mp h)
  simpa [e,x,Equiv.funSplitAt,Equiv.piSplitAt,ne] using vector_trial_bound x v nx

noncomputable def collision_frames (K : ℕ) {n : ℕ} (A : Finset (Cube n)) : Finset (Fin K → Frame n) :=
  univ.filter fun b => ∃ i j, i≠j ∧ ∃ y : Cube n, b i y∈A ∧ b j y∈A

theorem simultaneous_cap_bound {n : ℕ} (K : ℕ) (A : Finset (Cube n)) (zero : 0∉A) :
    (collision_frames K A).card * (2^n-1) ≤ K^2*A.card^2*Fintype.card (Fin K → Frame n) := by
  classical
  let pairs := (univ : Finset (Fin K × Fin K)).filter fun p => p.1≠p.2
  let S := pairs ×ˢ (A ×ˢ A)
  let hit (p : (Fin K × Fin K) × (Cube n × Cube n)) :=
    univ.filter fun b : Fin K → Frame n => b p.1.2 ((b p.1.1).symm p.2.1)=p.2.2
  have inc : collision_frames K A ⊆ S.biUnion hit := by
    intro b hb
    obtain ⟨i,j,ne,y,hu,hv⟩ := (mem_filter.mp hb).2
    exact mem_biUnion.mpr ⟨((i,j),(b i y,b j y)),mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,ne⟩,
      mem_product.mpr ⟨hu,hv⟩⟩,mem_filter.mpr ⟨mem_univ _,by simp⟩⟩
  have each (p) (hp : p∈S) : (hit p).card*(2^n-1) ≤ Fintype.card (Fin K → Frame n) := by
    obtain ⟨pair,words⟩ := mem_product.mp hp
    exact two_images _ _ (mem_filter.mp pair).2 _ _ (fun h => zero (h ▸ (mem_product.mp words).1))
  have bound := union_trial_bound S hit _ _ _ inc each
  have np : pairs.card ≤ K^2 := by simpa [pairs,sq] using (card_filter_le (s:=(univ : Finset (Fin K × Fin K))) (p:=fun p => p.1 ≠ p.2))
  have sz : S.card ≤ K^2*A.card^2 := by simpa [S,sq] using Nat.mul_le_mul_right (A.card*A.card) np
  exact bound.trans (Nat.mul_le_mul_right _ sz)

end Green53PairedComplements

#print axioms Green53PairedComplements.union_trial_bound
#print axioms Green53PairedComplements.two_images
#print axioms Green53PairedComplements.collision_frames
#print axioms Green53PairedComplements.simultaneous_cap_bound
