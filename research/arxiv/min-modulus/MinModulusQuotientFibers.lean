import MinModulusAnchoredSubsetSums
/-! Count the exterior subset sums mapping to a fixed residue under any finite quotient. -/
noncomputable section
open Finset
namespace Arxiv.«2607.08366».SubgroupPacking
variable {N : ℕ} [NeZero N]
variable {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]

def exterior (A B : Finset (G N)) := A.erase 0 \ B
def fiber (φ : G N →+ K) (E : Finset (G N)) (y : K) := E.powerset.filter (fun t => φ (subsetSum t)=y)
def kernelSize (φ : G N →+ K) := ((univ : Finset (G N)).filter (fun x => φ x=0)).card

theorem fiber_bound {A B : Finset (G N)} (valid : IsValidMod A) (ha : 0∈A)
    (sub : B ⊆ A.erase 0) (φ : G N →+ K) (inside : ∀ b∈B,φ b=0) (y : K) :
    2^B.card*(fiber φ (exterior A B) y).card ≤ kernelSize φ := by
  classical
  let E := exterior A B
  let T := fiber φ E y
  by_cases non : T.Nonempty
  · obtain ⟨t0,h0⟩ := non
    let P := B.powerset ×ˢ T
    let code := fun z : Finset (G N) × Finset (G N) => subsetSum z.1 + subsetSum z.2 - subsetSum t0
    have dis {s t : Finset (G N)} (hs : s ⊆ B) (ht : t ⊆ E) : Disjoint s t := by
      refine Finset.disjoint_left.mpr (fun x hx h => ?_)
      exact (mem_sdiff.mp (ht h)).2 (hs hx)
    have split {z : Finset (G N) × Finset (G N)} (hz : z∈P) :
        z.1 ⊆ B ∧ z.2 ⊆ E ∧ φ (subsetSum z.2)=y := by
      obtain ⟨a,b⟩ := mem_product.mp hz
      exact ⟨mem_powerset.mp a,mem_powerset.mp (mem_filter.mp b).1,(mem_filter.mp b).2⟩
    have inj : Set.InjOn code (P:Set _) := by
      intro z hz v hv eq
      obtain ⟨sz,tz,_⟩ := split hz
      obtain ⟨sv,tv,_⟩ := split hv
      have sum (s t : Finset (G N)) (hs : s ⊆ B) (ht : t ⊆ E) : subsetSum (s∪t)=subsetSum s+subsetSum t := sum_union (dis hs ht)
      have U {s t : Finset (G N)} (hs : s ⊆ B) (ht : t ⊆ E) : s∪t ⊆ A.erase 0 := union_subset (hs.trans sub) (ht.trans sdiff_subset)
      have same := anchored_injective valid ha (mem_powerset.mpr (U sz tz)) (mem_powerset.mpr (U sv tv))
        (by rw [sum _ _ sz tz,sum _ _ sv tv];exact sub_left_inj.mp eq)
      apply Prod.ext
      · ext x
        have equiv := Finset.ext_iff.mp same x
        by_cases hb : x∈B
        · have L : x∉z.2 := fun hx => (mem_sdiff.mp (tz hx)).2 hb
          have R : x∉v.2 := fun hx => (mem_sdiff.mp (tv hx)).2 hb
          simpa only [mem_union,L,R,or_false] using equiv
        · exact iff_of_false (fun hx => hb (sz hx)) (fun hx => hb (sv hx))
      · ext x
        have equiv := Finset.ext_iff.mp same x
        by_cases hb : x∈B
        · exact iff_of_false (fun hx => (mem_sdiff.mp (tz hx)).2 hb) (fun hx => (mem_sdiff.mp (tv hx)).2 hb)
        · have L : x∉z.1 := fun hx => hb (sz hx)
          have R : x∉v.1 := fun hx => hb (sv hx)
          simpa only [mem_union,L,R,false_or] using equiv
    have kernel : P.image code ⊆ (univ : Finset (G N)).filter (fun x => φ x=0) := by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      obtain ⟨sz,_,vz⟩ := split hz
      have zero : φ (subsetSum z.1)=0 := by
        rw [subsetSum,map_sum]
        exact sum_eq_zero fun b hb => inside b (sz hb)
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      simp only [code,map_sub,map_add,zero,vz,(mem_filter.mp h0).2,zero_add,sub_self]
    have cost := card_le_card kernel
    rw [card_image_of_injOn inj] at cost
    simpa only [P,T,E,card_product,card_powerset,kernelSize] using cost
  · have empty := Finset.not_nonempty_iff_eq_empty.mp non
    change 2^B.card*T.card ≤ _
    simp [empty]

#print axioms Arxiv.«2607.08366».SubgroupPacking.fiber_bound
end Arxiv.«2607.08366».SubgroupPacking
