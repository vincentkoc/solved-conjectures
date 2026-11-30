import Green60CircleRootSums

/-! # Normalizing each representation fibre to a short interval -/

namespace Green60NormalizedCircleFibre

open Finset Green60CircleRootSums

def window (N h : ℕ) : ℕ := h^2/(4*N)+1

theorem normalized {A : Finset ℕ} {s N h : ℕ} (pos : 0<N) (inside : A⊆Icc N (N+h)) :
    ∃ (a : ℕ) (T : Finset ℕ), T⊆range (window N h) ∧ T.card=(pairs A s).card ∧
      ∀ n∈T,∃ y : ℕ,(a+n)^2+y^2=2*s := by
  classical
  let U := (pairs A s).image rootSum
  have cards : U.card=(pairs A s).card := card_image_of_injOn injective
  rcases U.eq_empty_or_nonempty with empty|ne
  · exact ⟨0,∅,empty_subset _,by simpa [empty] using cards,by simp⟩
  let a := U.min' ne
  have ha : a∈U := min'_mem U ne
  obtain ⟨u,hu,e⟩ := mem_image.mp ha
  have lo (x) (hx : x∈U) : a≤x := min'_le U x hx
  let T := U.image (fun x => x-a)
  refine ⟨a,T,?_,(card_image_of_injOn (fun x hx y hy eq => by
    have := lo x hx; have := lo y hy
    change x-a=y-a at eq
    omega)).trans cards,?_⟩
  · intro n hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    have w := width inside hu hv (e ▸ lo _ hx)
    rw [e] at w
    rw [mem_range,window,Nat.lt_add_one_iff,Nat.le_div_iff_mul_le (by positivity)]
    simpa only [mul_comm] using w
  · intro n hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨_,_,sorted,eq⟩ := pair_mem.mp hv
    have hsum : a+(rootSum v-a)=rootSum v := by have := lo _ hx; omega
    refine ⟨v.2-v.1,?_⟩
    rw [hsum,rootSum,←eq]
    zify [sorted]
    ring

end Green60NormalizedCircleFibre

#print axioms Green60NormalizedCircleFibre.normalized
