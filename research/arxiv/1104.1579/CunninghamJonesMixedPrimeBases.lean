import CunninghamJonesSmoothPrimePowers

/-! Positive lower density for prime generators of mixed Jones degrees. -/
namespace CunninghamChain.JonesSmoothOrders
open Polynomial Finset Filter Topology Erdos478.SplittingDensity Erdos478.RootMoments
open scoped Classical
noncomputable section

/-- A single test prime gives an explicit lower bound for the class of
degree primes whose orders all contain it. -/
theorem common_lower (A : PrimeAverage) (a : Finset Nat.Primes) (i : Nat.Primes)
    {c : ℝ} (hc : c<(1-(a.card:ℝ)/i.val)*weight i) :
    ∀ᶠ X : ℕ in atTop, c<A.avg X (event (common a i)) := by
  have bound := mass_le a {i} i.property.pos (by simp)
  simp only [meanSize,sum_singleton] at bound
  have H := ((progression_mean A i.property.pos).sub (splitting_mean A a {i})).eventually_const_lt
    (show c<weight i-splittingMass a {i} by nlinarith only [hc,bound])
  filter_upwards [H] with X hx
  have le := A.mono X (a:=progression i-splittingCount a {i}) (b:=event (common a i)) (by
    intro q hq
    have z := count_le_common_add_splits a {i} hq
    by_cases h : common a i q <;> simpa [count,event,Finset.filter_singleton,h,sub_le_iff_le_add] using z)
  rw [map_sub] at le
  exact hx.trans_le le

/-- Every degree with prime factors from one common-order class works,
simultaneously for every smooth coefficient. -/
theorem smooth_mixed_degree {B m j : ℕ} {i : Nat.Primes} (hB : B < i.val)
    (hm : m∈jonesSmoothCoefficients B) (hj : 0<j)
    (degrees : ∀ q : ℕ, q.Prime → q ∣ j → common (generators B) i q) :
    Irreducible ((jonesSumPolynomial m j).map (Int.castRingHom ℚ)) := by
  have larger {q : ℕ} (hq : q.Prime) (hd : q ∣ j) : i.val<q :=
    (Nat.le_of_dvd (by have := hq.one_lt; omega) (degrees q hq hd).1).trans_lt
      (by have := hq.one_lt; omega)
  apply jones_irreducible_of_common_order (k:=i.val) hm.1 hj
  · by_contra h
    obtain ⟨q,hq,hqm,hqj⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact (hB.trans (larger hq hqj)).not_ge (hm.2 q hq hqm)
  · exact fun hd => (lt_irrefl i.val) (larger i.property hd)
  · intro p hp hpm q hq hqj
    exact (degrees q hq hqj).2 ⟨p,hp⟩ (mem_generators.mpr (hm.2 p hp hpm))

#print axioms common_lower
#print axioms smooth_mixed_degree

end
end CunninghamChain.JonesSmoothOrders
