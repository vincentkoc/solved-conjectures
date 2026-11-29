import CunninghamJonesCommonPrimeDensity
import CunninghamJonesCommonOrder
import CunninghamJonesSmoothDensity
import Erdos478PrimeProportions

/-! Simultaneous irreducibility for unbounded smooth coefficients in prime-power degrees. -/
namespace CunninghamChain.JonesSmoothOrders
open Polynomial Finset Filter Topology Erdos478.SplittingDensity Erdos478.RootMoments
open scoped Classical
noncomputable section

theorem mean_one_of_many (A : PrimeAverage) {a : Finset Nat.Primes} {B r : ℕ} {P : ℕ → Prop}
    (h : ∀ q, q.Prime → manyCommon a B r q → P q) :
    Tendsto (fun X => A.avg X (event P)) atTop (𝓝 1) := by
  let F := event (fun q => ¬P q)
  have z : Tendsto (fun X => A.avg X F) atTop (𝓝 0) := by
    refine squeeze_zero (fun X => ?_) (fun X => ?_) (common_failure_mean A a B r)
    · have b := A.mono X (a:=0) (b:=F) fun q _ => by
        simp only [Pi.zero_apply,F,event]; split_ifs <;> norm_num
      simpa only [map_zero] using b
    · apply A.mono
      intro q hq
      simp only [F,event]
      have imp := h q hq
      split_ifs <;> norm_num
      tauto
  have eq : event P=1-F := by
    funext q; by_cases hp : P q <;> simp [F,event,hp]
  rw [eq]
  simpa only [map_sub,sub_zero] using (constant_mean A).sub z

/-- The canonical smooth coefficient set has no bound on the exponents or
on the number of distinct prime divisors other than the fixed prime cutoff. -/
def smoothPowers (B q : ℕ) : Prop :=
  ∀ m ∈ jonesSmoothCoefficients B, ∀ e : ℕ,
    Irreducible ((jonesSumPolynomial m (q^e)).map (Int.castRingHom ℚ))

def generators (B : ℕ) : Finset Nat.Primes := (range (B+1)).subtype Nat.Prime

theorem mem_generators {p : Nat.Primes} {B : ℕ} : p∈generators B ↔ p.val≤B :=
  Finset.mem_subtype.trans (mem_range.trans Nat.lt_succ_iff)

theorem all_smooth_powers {B q : ℕ} (hq : q.Prime) (h : manyCommon (generators B) B 1 q) :
    smoothPowers B q := by
  obtain ⟨s,hs,hit⟩ := h
  obtain ⟨i,hi⟩ := card_pos.mp hs
  obtain ⟨hBi,hlo,hord⟩ := hit i hi
  have hlt : i.val<q := (Nat.le_of_dvd (by have := hq.one_lt; omega) hlo).trans_lt
    (by have := hq.one_lt; omega)
  intro m hm e
  have hm' := hm.2
  have hqm : ¬q ∣ m := fun hv => (by omega : ¬ q≤B) (hm' q hq hv)
  have hneq : ¬i.val ∣ q := fun hd =>
    hlt.ne ((Nat.prime_dvd_prime_iff_eq i.property hq).mp hd)
  apply jones_irreducible_of_common_order hm.1 (Nat.pow_pos hq.pos)
    ((hq.coprime_iff_not_dvd.mpr hqm).symm.pow_right e) (fun hd => hneq (i.property.dvd_of_dvd_pow hd))
  intro p hp hpm t ht htj
  have eq := (Nat.prime_dvd_prime_iff_eq ht hq).mp (ht.dvd_of_dvd_pow htj)
  subst t
  exact hord ⟨p,hp⟩ (mem_generators.mpr (hm' p hp hpm))

theorem smooth_power_mean (A : PrimeAverage) (B : ℕ) :
    Tendsto (fun X => A.avg X (event (smoothPowers B))) atTop (𝓝 1) :=
  mean_one_of_many A fun _ hq h => all_smooth_powers hq h

/-- Convert a prime average to the ordinary count through X. -/
theorem ordinary_event_eq (pit : Erdos478.GapDensity.DegreeOnePrimeIdealTheorem)
    (X : ℕ) (P : ℕ → Prop) :
    (Erdos478.GapDensity.countingAverage pit).avg X (event P)=
      ((X.primesLE.filter P).card:ℝ)/X.primeCounting := by
  change (X.primeCounting:ℝ)⁻¹ * (∑ p∈X.primesLE, if P p then 1 else 0)=_
  rw [div_eq_inv_mul,card_filter]
  push_cast
  rfl

theorem smooth_density_of_pit (pit : Erdos478.GapDensity.DegreeOnePrimeIdealTheorem) (B : ℕ) :
    Tendsto (fun X : ℕ => ((X.primesLE.filter (smoothPowers B)).card:ℝ)/X.primeCounting)
      atTop (𝓝 1) :=
  (smooth_power_mean (Erdos478.GapDensity.countingAverage pit) B).congr
    (fun X => ordinary_event_eq pit X _)

#print axioms mean_one_of_many
#print axioms all_smooth_powers
#print axioms smooth_power_mean
#print axioms smooth_density_of_pit

end
end CunninghamChain.JonesSmoothOrders
