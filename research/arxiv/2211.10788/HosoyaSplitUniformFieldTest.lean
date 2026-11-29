import HosoyaSplitCoindexEquivalence

/-! Beyond the fixed primes up to eleven, the source test is a splitting
condition in every conductor, without a conductor-dependent exceptional set. -/
namespace Arxiv.«2211.10788».HosoyaSplitDensity
open Polynomial QuinticTests DicksonDivisors
noncomputable section

def sourceSplits (q p : ℕ) : Prop := 11<p ∧ q∣p-1 ∧ (toric (ZMod p) q false).Splits

theorem prime_source_splits {p q : ℕ} [Fact p.Prime] (qp : 0<q) :
    sourceTest q p ↔ sourceSplits q p := by
  have root_test (large : 11<p) (L : Logs p) (d : q∣p-1) :
      (toric (ZMod p) q false).Splits ↔ q∣coindex p := by
    have two : (2:ZMod p)≠0 := by
      exact_mod_cast (ZMod.natCast_eq_zero_iff 2 p).not.mpr
        (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    have el : (11:ZMod p)≠0 := by
      exact_mod_cast (ZMod.natCast_eq_zero_iff 11 p).not.mpr
        (Nat.not_dvd_of_pos_of_lt (by decide) large)
    obtain ⟨h,eq⟩ := d
    have ord : orderOf (L.g:ZMod p)=h*q := L.order.trans (eq.trans (Nat.mul_comm q h))
    have prim := (IsPrimitiveRoot.orderOf (L.g:ZMod p)).pow (by rw [L.order];omega) ord
    rw [toric_split_iff two el L.sq qp prim false,←L.src,L.power_test qp (Dvd.intro h eq.symm) L.a,
      L.coindex_eq large,Nat.dvd_gcd_iff]
    simp [(Dvd.intro h eq.symm : q∣p-1)]
  constructor
  · rintro ⟨_,large,sq,hit⟩
    obtain ⟨L⟩ := exists_logs large sq
    have d : q∣p-1 := (L.coindex_eq large ▸ hit).trans (Nat.gcd_dvd_left ..)
    exact ⟨large,d,(root_test large L d).mpr hit⟩
  · rintro ⟨large,d,sp⟩
    obtain ⟨x,hx⟩ := sp.exists_eval_eq_zero (degree_ne_of_natDegree_ne (n:=0) (by
      rw [(toric_degree (ZMod p) qp false).natDegree_eq];exact (Nat.mul_pos (by decide : 0<2) qp).ne'))
    change ((X^q)^2+C (3:ZMod p)*X^q+1).eval x=0 at hx
    simp only [eval_add,eval_pow,eval_mul,eval_C,eval_X,eval_one] at hx
    have sq : IsSquare (5:ZMod p) := (isSquare_iff_exists_sq _).mpr
      ⟨2*x^q+3,by linear_combination -4*hx⟩
    obtain ⟨L⟩ := exists_logs large sq
    exact ⟨inferInstance,large,sq,(root_test large L d).mp sp⟩

#print axioms prime_source_splits
end
end Arxiv.«2211.10788».HosoyaSplitDensity
