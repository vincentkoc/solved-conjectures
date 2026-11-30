import HosoyaDicksonPrimeSupport
import HosoyaIsolatedDivisorIndices

/-! A choice-independent multiplicative order for a prime-field trace. -/
namespace Arxiv.«2211.10788».AlmostPrimeSupport
open Polynomial DicksonDivisors DicksonDivisors.PrimeFieldTrace

noncomputable def traceOrder {p : ℕ} [Fact p.Prime] (a : ZMod p) : ℕ :=
  orderOf (Classical.choose (lift_trace (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)))

theorem traceOrder_eq_lift {p : ℕ} [Fact p.Prime] {a : ZMod p}
    {u : AlgebraicClosure (ZMod p)} (hu : u ≠ 0)
    (tr : u+u⁻¹ = algebraMap _ _ a) : traceOrder a = orderOf u := by
  let L := lift_trace (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
  obtain ⟨hv,ev⟩ := Classical.choose_spec L
  change orderOf (Classical.choose L) = _
  rcases (same_trace hv hu).mp (ev.trans tr.symm) with h|h
  · rw [h]
  · rw [h]
    apply Nat.dvd_antisymm
    · rw [orderOf_dvd_iff_pow_eq_one,inv_pow,pow_orderOf_eq_one,inv_one]
    · rw [orderOf_dvd_iff_pow_eq_one]
      have hn := pow_orderOf_eq_one u⁻¹
      simpa only [inv_pow,inv_eq_one] using hn

theorem traceOrder_dvd_iff {p : ℕ} [Fact p.Prime] (a : ZMod p) (n : ℕ) :
    traceOrder a ∣ n ↔ D n a=2 := by
  let f := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  obtain ⟨u,hu,tr⟩ := lift_trace (f a)
  rw [traceOrder_eq_lift hu tr,orderOf_dvd_iff_pow_eq_one,← f.injective.eq_iff,
    map_D,map_ofNat,←tr,D_lift hu,trace_two (pow_ne_zero n hu)]

theorem traceOrder_pos {p : ℕ} [hp : Fact p.Prime] (a : ZMod p) : 0 < traceOrder a := by
  let f := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  obtain ⟨u,hu,tr⟩ := lift_trace (f a)
  have hp' := hp.out.two_le
  obtain h|h := trace_orientation hu tr
  · have e := (in_torus hp.out.pos false hu).mpr h
    rw [traceOrder_eq_lift hu tr]
    exact Nat.pos_of_dvd_of_pos (orderOf_dvd_iff_pow_eq_one.mpr e)
      (show 0 < torusSize p false by simp [torusSize]; omega)
  · have e := (in_torus hp.out.pos true hu).mpr h
    exact Nat.pos_of_dvd_of_pos ((traceOrder_eq_lift hu tr).symm ▸ orderOf_dvd_iff_pow_eq_one.mpr e)
      (show 0 < torusSize p true by simp [torusSize])

theorem traceOrder_D {p : ℕ} [Fact p.Prime] (a : ZMod p) (n : ℕ) :
    traceOrder (D n a) = traceOrder a / (n.gcd (traceOrder a)) := by
  let f := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  obtain ⟨u,hu,tr⟩ := lift_trace (f a)
  have lifted : u^n+(u^n)⁻¹=f (D n a) := by rw [map_D,←tr,D_lift hu]
  rw [traceOrder_eq_lift (pow_ne_zero n hu) lifted,traceOrder_eq_lift hu tr,Nat.gcd_comm]
  by_cases nz : n=0
  · subst n
    have pos := traceOrder_pos a
    rw [traceOrder_eq_lift hu tr] at pos
    simp [Nat.div_self pos]
  · exact orderOf_pow' u nz

theorem source_trace_order {p : ℕ} [Fact p.Prime] (h5 : p≠5) :
    traceOrder (-3:ZMod p)=fibonacciStepRank p 1 := by
  have both (n : ℕ) := (traceOrder_dvd_iff (-3:ZMod p) n).trans (base_two h5 n)
  exact Nat.dvd_antisymm ((both _).mpr dvd_rfl) ((both _).mp dvd_rfl)

theorem target_trace_at_hit {p s : ℕ} [Fact p.Prime] (h11 : p≠11)
    (hs : p ∣ lucasFibonacciSum s) : D s (-3:ZMod p)=27/11 := by
  have nz : (11:ZMod p)≠0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff 11 p).not.mpr
      (fun h => h11 ((Nat.prime_dvd_prime_iff_eq Fact.out (by decide)).mp h))
  have hz := congrArg (Int.castRingHom (ZMod p)) (upper_trace_multiple s)
  simp only [map_sub,map_mul,map_ofNat,map_D,map_neg,Int.coe_castRingHom,Int.cast_natCast,
    (ZMod.natCast_eq_zero_iff ..).mpr hs,mul_zero,zero_mul] at hz
  exact (eq_div_iff nz).mpr (by linear_combination hz)

#print axioms traceOrder_eq_lift
#print axioms traceOrder_dvd_iff
#print axioms traceOrder_pos
#print axioms traceOrder_D
#print axioms source_trace_order
#print axioms target_trace_at_hit
end Arxiv.«2211.10788».AlmostPrimeSupport
