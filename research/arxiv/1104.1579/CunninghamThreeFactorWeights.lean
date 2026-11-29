import CunninghamFourFactorCutoff

/-! A discrete Richert weight for three disjoint divisor ranges. -/
namespace CunninghamChain.ThreeFactor
open Finset

/-- Eight times the weight. Only the three ranges below h^16 carry a penalty. -/
def penalty (h q : ℕ) : ℕ :=
  if q < h^8 then 5 else if q < h^12 then 4 else if q < h^16 then 2 else 0

theorem cover_factor {h q : ℕ} (rough : h^6≤q) : h^16 ≤ q*h^(2*penalty h q) := by
  unfold penalty
  split_ifs with a b c
  · simpa only [show (16:ℕ)=6+2*5 by decide,pow_add] using Nat.mul_le_mul_right (h^(2*5)) rough
  · have := Nat.mul_le_mul_right (h^(2*4)) (Nat.le_of_not_lt a)
    rwa [←pow_add] at this
  · have := Nat.mul_le_mul_right (h^(2*2)) (Nat.le_of_not_lt b)
    rwa [←pow_add] at this
  · simpa using Nat.le_of_not_lt c

private theorem cover_list (h : ℕ) (L : List ℕ) (rough : ∀ q∈L, h^6≤q) :
    h^(16*L.length) ≤ L.prod*h^(2*(L.map (penalty h)).sum) := by
  induction L with
  | nil => simp
  | cons q l ih =>
    have one := cover_factor (rough q (by simp))
    have tail := ih (fun x hx => rough _ (by simp [hx]))
    convert Nat.mul_le_mul one tail using 1 <;>
      simp only [List.length_cons,List.prod_cons,List.map_cons,List.sum_cons,Nat.mul_add,
        Nat.mul_one,pow_add] <;> ring

/-- Four or more factors in a rough number of the size of a Cunningham
successor incur a penalty of at least eight, including multiplicity. -/
theorem penalty_ge_eight {h n : ℕ} (hh : 2≤h) (np : 0<n) (size : n≤2*h^48+1)
    (rough : ∀ q : ℕ, q.Prime → q∣n → h^6≤q) (many : 4≤n.primeFactorsList.length) :
    8≤(n.primeFactorsList.map (penalty h)).sum := by
  have hp : 0<h := by omega
  have covered := cover_list h n.primeFactorsList (fun q hq =>
    rough q (Nat.prime_of_mem_primeFactorsList hq) (Nat.dvd_of_mem_primeFactorsList hq))
  rw [Nat.prod_primeFactorsList np.ne'] at covered
  by_contra! small
  have low : h^64≤h^(16*n.primeFactorsList.length) :=
    Nat.pow_le_pow_right hp (by omega)
  have high : h^(2*(n.primeFactorsList.map (penalty h)).sum)≤h^14 :=
    Nat.pow_le_pow_right hp (by omega)
  have bound := low.trans (covered.trans (Nat.mul_le_mul_left n high))
  have factor : h^64=h^50*h^14 := by rw [←pow_add]
  rw [factor] at bound
  have contradiction := Nat.le_of_mul_le_mul_right bound (pow_pos hp 14)
  have min : 4≤h^2 := by nlinarith [Nat.mul_self_le_mul_self hh]
  have nz : 0<h^48 := pow_pos hp _
  rw [show (50:ℕ)=48+2 by decide,pow_add] at contradiction
  nlinarith [Nat.mul_le_mul_left (h^48) min]

#print axioms cover_factor
#print axioms penalty_ge_eight
end CunninghamChain.ThreeFactor
