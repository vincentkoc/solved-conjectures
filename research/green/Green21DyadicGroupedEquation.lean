import Green21DyadicSubsetProfile

/-! # A congruence forces high order in each occupied coordinate level -/

namespace Green21DyadicGroupedEquation

open Finset Green21ExactDyadicOrder Green21DyadicLevelSums Green21DyadicSubsetProfile

theorem groups {k r L : ℕ} (a : Fin k → ℤ) (ha : Controlled a L)
    (I : Finset (Fin k)) (v : Fin k → ℕ) (u : Fin k → ℤ) (w : ℤ) (hw : ¬2∣w)
    (digits : ∀ i∈I, (2:ℤ)^L ∣ u i-w)
    (separate : ∀ i∈I,∀ j∈I,∀ s∈orders a,∀ t∈orders a,
      v i+s=v j+t → v i=v j)
    (eq : (2:ℤ)^r ∣ ∑ i∈I,a i*(2^v i*u i)) :
    ∀ i∈I, ∃ J : Finset (Fin k), i∈J ∧ r≤v i+ord (∑ j∈J,a j) := by
  classical
  let T := I.image v
  let J := fun t => I.filter fun i => v i=t
  let B := fun t => ∑ i∈J t, a i*(2^v i*u i)
  have hb : ∀ t∈T, B t≠0 ∧ ord (B t)=t+ord (∑ i∈J t,a i) := by
    intro t ht
    obtain ⟨i,hi,vi⟩ := mem_image.mp ht
    have inJ : i∈J t := mem_filter.mpr ⟨hi,vi⟩
    obtain ⟨non,low⟩ := ha (J t) ⟨i,inJ⟩
    have freeze : B t=∑ i∈J t,a i*(2^t*u i) := by
      apply sum_congr rfl
      intro j hj
      rw [(mem_filter.mp hj).2]
    rw [freeze]
    exact weighted _ a u w L t hw non low (fun j hj => digits j (mem_filter.mp hj).1)
  have inj : ∀ s∈T,∀ t∈T, ord (B s)=ord (B t) → s=t := by
    intro s hs t ht e
    rw [(hb s hs).2,(hb t ht).2] at e
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    exact separate i hi j hj _ (mem_orders a _) _ (mem_orders a _) e
  have same : ∑ t∈T,B t = ∑ i∈I,a i*(2^v i*u i) :=
    sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem v hi) _
  have high := all_high T B (fun t ht => (hb t ht).1) inj (same.symm ▸ eq)
  intro i hi
  have ht : v i∈T := mem_image_of_mem v hi
  exact ⟨J (v i),mem_filter.mpr ⟨hi,rfl⟩,(hb (v i) ht).2 ▸ high (v i) ht⟩

end Green21DyadicGroupedEquation

#print axioms Green21DyadicGroupedEquation.groups
