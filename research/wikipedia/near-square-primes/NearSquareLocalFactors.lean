import NearSquareLocalRoots
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-! # The local factors for squarefree values of n²+1 -/

open Finset
namespace PrimesAndPerfectSquares.SquarefreeDensity

/-- One Newton correction when the modulus squares to zero. -/
private theorem lift_root {R : Type*} [CommRing R] {x q k u : R}
    (h : x^2+1=q*k) (h2 : 2*u=1+q) (hq : q^2=0) :
    (x*(1+u*q*k))^2+1=0 := by
  linear_combination (1+u*q*k)^2*h - q*k*h2 + (2*u*k^2-u^2*k^2+u^2*q*k^3-k)*hq

def roots (p : ℕ) [NeZero p] : Finset (ZMod (p^2)) := univ.filter (fun x => x^2+1=0)

@[simp] theorem mem_roots {p : ℕ} [NeZero p] (x : ZMod (p^2)) : x ∈ roots p ↔ x^2+1=0 := by
  simp [roots]

theorem root_exists {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    ∃ x : ZMod (p^2), x^2+1=0 := by
  let : Fact p.Prime := ⟨hp⟩
  have hs := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega : p%4 ≠ 3)
  obtain ⟨a,ha⟩ := hs
  have hdiv : p ∣ a.val^2+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [ZMod.natCast_zmod_val, pow_two, ← ha]
    simp
  obtain ⟨k,hk⟩ := hdiv
  have hu : 2*(p/2+1)=1+p := by omega
  have hq : (p : ZMod (p^2))^2=0 := by simpa only [← Nat.cast_pow] using (ZMod.natCast_self (p^2))
  refine ⟨_,lift_root (R := ZMod (p^2)) (x := (a.val : ℕ)) (q := (p:ℕ))
    (k := (k:ℕ)) (u := (p/2+1:ℕ)) ?_ ?_ hq⟩
  · exact_mod_cast congrArg (fun n : ℕ => (n : ZMod (p^2))) hk
  · exact_mod_cast congrArg (fun n : ℕ => (n : ZMod (p^2))) hu

theorem local_factor {p : ℕ} [NeZero p] (hp : p.Prime) :
    (roots p).card = if p%4=1 then 2 else 0 := by
  by_cases ht : p = 2
  · subst p
    exact (by decide : ((Finset.univ : Finset (ZMod 4)).filter (fun x => x^2+1=0)).card = 0)
  let : Fact p.Prime := ⟨hp⟩
  let f := ZMod.castHom (show p ∣ p^2 by exact dvd_pow_self p (by decide)) (ZMod p)
  have htwo : (2 : ZMod p) ≠ 0 :=
    fun hz => ht ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp hz))
  split_ifs with h
  · obtain ⟨x,hx⟩ := root_exists hp h
    have hfx : f x ≠ 0 := by
      intro hz
      have hh := congrArg f hx
      simp [map_add,map_pow,hz] at hh
    have hne : x ≠ -x := by
      intro he
      have hn := congrArg f he
      rw [map_neg] at hn
      have hmul : 2 * f x = 0 := by linear_combination hn
      exact hfx ((mul_eq_zero.mp hmul).resolve_left htwo)
    have heq : roots p = {x,-x} := by
      ext y
      rw [mem_roots,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · exact roots_opposite hp ht x y hx
      · rintro (rfl|rfl) <;> simpa using hx
    simp [heq,hne]
  · apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hz := congrArg f ((mem_roots x).mp hx)
    simp only [map_add,map_pow,map_one,map_zero] at hz
    have hs : IsSquare (-1 : ZMod p) := ⟨f x,by linear_combination -hz⟩
    have ha := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp hs
    have ho := hp.eq_two_or_odd.resolve_left ht
    omega

end PrimesAndPerfectSquares.SquarefreeDensity

#print axioms PrimesAndPerfectSquares.SquarefreeDensity.mem_roots
#print axioms PrimesAndPerfectSquares.SquarefreeDensity.root_exists
#print axioms PrimesAndPerfectSquares.SquarefreeDensity.local_factor
