import ThetaThirtyTwoLinearScan
import ThetaOrbitZeroObstruction

/-! A natural-number primitive-root certificate and two canonical sums in the same residue class. -/
namespace Arxiv.«2501.03234».ThetaThirtyTwoWitnesses
open Finset ThetaDiagonal ThetaThirtyTwoLinearScan

theorem certificate {p m a : ℕ} [Fact p.Prime] [NeZero m] (hp : p=2*m+1) (ha : 0 < a) (hlt : a < p)
    (hpow : a^(2*m)%p=1) (hfac : ∀ q∈(2*m).primeFactors,a^(2*m/q)%p≠1) :
    S p % 32=output p a m % 32 := by
  have h1 := ZMod.val_one'' (Fact.out : p.Prime).ne_one
  have hv : (a : ZMod p).val=a := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt hlt]
  let g : U p := Units.mk0 (a : ZMod p) (fun he => by rw [he,ZMod.val_zero] at hv;omega)
  have he (n : ℕ) : g^n=1 ↔ a^n%p=1 := by
    have hx : ((g^n : U p):ZMod p).val=a^n%p := by
      change ((a:ZMod p)^n).val=_
      rw [←Nat.cast_pow,ZMod.val_natCast]
    constructor
    · intro h;rw [←hx,h];simp [h1]
    · intro h;apply Units.ext;apply ZMod.val_injective p;rw [hx,h];simp [h1]
  have hg : orderOf g=2*m := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by have := NeZero.pos m;omega) ((he _).mpr hpow)
    intro q hq hd h
    exact hfac q (Nat.mem_primeFactors.mpr ⟨hq,hd,by have := NeZero.pos m;omega⟩) ((he _).mp h)
  have H := ThetaThirtyTwoLinearScan.original hg hp
  change S p%32=output p (a : ZMod p).val m%32 at H
  rwa [hv] at H

set_option maxRecDepth 20000 in
theorem examples : S 113 % 32=0 ∧ S 241 % 32=16 := by
  have : Fact (Nat.Prime 113) := ⟨by decide⟩
  have : Fact (Nat.Prime 241) := ⟨by decide⟩
  constructor
  · exact (certificate (p:=113) (m:=56) (a:=3) (by decide) (by decide) (by decide)
      (by decide) (by
        intro q hq
        obtain ⟨hq,hd,_⟩ := Nat.mem_primeFactors.mp hq
        change q∣2^4*7 at hd
        rcases hq.dvd_mul.mp hd with h|h
        · have e := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow h)
          subst q;decide
        · have e := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 7)).mp h
          subst q;decide)).trans (by decide)
  · exact (certificate (p:=241) (m:=120) (a:=7) (by decide) (by decide) (by decide)
      (by decide) (by
        intro q hq
        obtain ⟨hq,hd,_⟩ := Nat.mem_primeFactors.mp hq
        change q∣2^4*(3*5) at hd
        rcases hq.dvd_mul.mp hd with h|h
        · have e := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow h)
          subst q;decide
        · rcases hq.dvd_mul.mp h with h|h
          · have e := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).mp h
            subst q;decide
          · have e := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)).mp h
            subst q;decide)).trans (by decide)

#print axioms certificate
#print axioms examples
end Arxiv.«2501.03234».ThetaThirtyTwoWitnesses
