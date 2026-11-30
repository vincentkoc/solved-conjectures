import Green21DyadicForbiddenGaps
import Green21DyadicLevelSums

/-! # A finite profile of dyadic coefficient sums -/

namespace Green21DyadicSubsetProfile

open Finset Green21ExactDyadicOrder Green21DyadicLevelSums Green21DyadicForbiddenGaps

def orders {k : ℕ} (a : Fin k → ℤ) : Finset ℕ :=
  (univ : Finset (Finset (Fin k))).image fun I => ord (∑ i∈I,a i)

theorem mem_orders {k : ℕ} (a : Fin k → ℤ) (I : Finset (Fin k)) :
    ord (∑ i∈I,a i)∈orders a := mem_image_of_mem _ (mem_univ I)

theorem card_orders {k : ℕ} (a : Fin k → ℤ) : (orders a).card ≤ 2^k := by
  simpa [orders] using (card_image_le (s := (univ : Finset (Finset (Fin k))))
    (f := fun I => ord (∑ i∈I,a i)))

def Controlled {k : ℕ} (a : Fin k → ℤ) (L : ℕ) : Prop :=
  ∀ I : Finset (Fin k), I.Nonempty →
    (∑ i∈I,a i)≠0 ∧ ∀ i∈I, ord (∑ j∈I,a j)<ord (a i)+L

theorem all_high {ι : Type*} [DecidableEq ι] (T : Finset ι) (z : ι → ℤ)
    (nonzero : ∀ t∈T,z t≠0)
    (different : ∀ s∈T,∀ t∈T,ord (z s)=ord (z t) → s=t)
    {r : ℕ} (sum : (2:ℤ)^r ∣ ∑ t∈T,z t) : ∀ t∈T,r≤ord (z t) := by
  intro t ht
  obtain ⟨s,hs,hmin⟩ := T.exists_min_image (fun i => ord (z i)) ⟨t,ht⟩
  have ⟨hn,eq⟩ := dominant T z hs (nonzero s hs) (by
    intro j hj ne
    exact Or.inl ((hmin j hj).lt_of_ne (fun e => ne (different s hs j hj e).symm)))
  obtain h|h := divides.mp sum
  · exact False.elim (hn h)
  · exact (eq ▸ h).trans (hmin t ht)

end Green21DyadicSubsetProfile

#print axioms Green21DyadicSubsetProfile.all_high
