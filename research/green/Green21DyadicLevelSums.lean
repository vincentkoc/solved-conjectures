import Green21ExactDyadicOrder

/-! # Lowest nonzero digit in a sum grouped by coordinate order -/

namespace Green21DyadicLevelSums

open Finset Green21ExactDyadicOrder

theorem unit_sum {ι : Type*} (I : Finset ι) (a u : ι → ℤ) (w : ℤ) (L : ℕ)
    (hw : ¬2∣w) (hs : (∑ i∈I,a i)≠0)
    (hL : ∀ i∈I, ord (∑ j∈I,a j) < ord (a i)+L)
    (digits : ∀ i∈I, (2:ℤ)^L∣u i-w) :
    (∑ i∈I,a i*u i)≠0 ∧ ord (∑ i∈I,a i*u i)=ord (∑ j∈I,a j) := by
  have odd := odd_order hw
  have same : ord ((∑ i∈I,a i)*w)=ord (∑ i∈I,a i) := by
    rw [of_product hs odd.1,odd.2,Nat.add_zero]
  have hd : (2:ℤ)^(ord (∑ j∈I,a j)+1) ∣ (∑ i∈I,a i*u i)-(∑ i∈I,a i)*w := by
    rw [sum_mul,←sum_sub_distrib]
    apply dvd_sum
    intro i hi
    rw [←mul_sub]
    have p := mul_dvd_mul (padicValInt_dvd (p := 2) (a i)) (digits i hi)
    change (2:ℤ)^(ord (a i))*2^L ∣ a i*(u i-w) at p
    rw [←pow_add] at p
    exact (pow_dvd_pow _ (by have := hL i hi; omega)).trans p
  rw [←same] at hd
  simpa only [same] using transfer (mul_ne_zero hs odd.1) hd

theorem weighted {ι : Type*} (I : Finset ι) (a u : ι → ℤ) (w : ℤ) (L v : ℕ)
    (hw : ¬2∣w) (hs : (∑ i∈I,a i)≠0)
    (hL : ∀ i∈I, ord (∑ j∈I,a j)<ord (a i)+L)
    (digits : ∀ i∈I, (2:ℤ)^L∣u i-w) :
    let z := ∑ i∈I,a i*((2:ℤ)^v*u i)
    z≠0 ∧ ord z=v+ord (∑ j∈I,a j) := by
  obtain ⟨hn,h⟩ := unit_sum I a u w L hw hs hL digits
  have split : (∑ i∈I,a i*((2:ℤ)^v*u i)) = 2^v * ∑ i∈I,a i*u i := by
    rw [mul_sum]
    apply sum_congr rfl
    intros
    ring
  dsimp only
  rw [split]
  exact ⟨mul_ne_zero (by positivity) hn,by rw [of_product (by positivity) hn,pow_order,h]⟩

theorem dominant {ι : Type*} [DecidableEq ι] (I : Finset ι) (z : ι → ℤ) {i : ι}
    (hi : i∈I) (hn : z i≠0) (lt : ∀ j∈I, j≠i → ord (z i)<ord (z j) ∨ z j=0) :
    (∑ j∈I,z j)≠0 ∧ ord (∑ j∈I,z j)=ord (z i) := by
  apply transfer hn
  rw [←sum_erase_add _ _ hi,add_sub_cancel_right]
  apply dvd_sum
  intro j hj
  obtain ⟨ne,mem⟩ := mem_erase.mp hj
  rw [divides]
  rcases lt j mem ne with h|h
  · exact Or.inr (by omega)
  · exact Or.inl h

end Green21DyadicLevelSums

#print axioms Green21DyadicLevelSums.weighted
#print axioms Green21DyadicLevelSums.dominant
