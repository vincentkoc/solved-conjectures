import Green60InertCircleCapacity
import Green60NormalizedCircleFibre
import HosoyaLargerSieveInequality

/-! # The finite larger sieve for root sums on one circle -/

namespace Green60CircleLargerSieve

open Finset Real Green60InertCircleCapacity Green60CircleRootSums Green60NormalizedCircleFibre
open Arxiv.«2211.10788».HosoyaLargerSieve

def cap (p : ℕ) : ℕ := if p%4=3 then (p+3)/2 else p

theorem cap_pos {p : ℕ} (pr : p.Prime) : 0<cap p := by
  have := pr.two_le
  unfold cap
  split <;> omega

theorem allowed {a s : ℕ} {T : Finset ℕ} (h : ∀ n∈T,∃ y : ℕ,(a+n)^2+y^2=2*s)
    {p : ℕ} (pr : p.Prime) : residueCount T p≤cap p := by
  classical
  let _ : Fact p.Prime := ⟨pr⟩
  let U := T.image fun u : ℕ => (u : ZMod p)
  have ambient : U.card≤p := (card_le_univ U).trans_eq (ZMod.card p)
  change U.card≤cap p
  unfold cap
  split
  next hp =>
    have inert : ¬IsSquare (-1 : ZMod p) := by simp [FiniteField.isSquare_neg_one_iff,ZMod.card,hp]
    have two : (2 : ZMod p)≠0 := by
      have lt : 2<p := by omega
      intro e
      have z : ((2 : ℕ) : ZMod p)=0 := by simpa using e
      exact (Nat.not_dvd_of_pos_of_lt (by norm_num) lt) ((ZMod.natCast_eq_zero_iff 2 p).mp z)
    let V := candidates (2*(s:ZMod p))
    have inj : Set.InjOn (fun z : ZMod p => (a:ZMod p)+z) (U : Set (ZMod p)) :=
      fun _ _ _ _ eq => add_left_cancel eq
    have sub : U.image (fun z : ZMod p => (a:ZMod p)+z) ⊆ V := by
      intro t ht
      obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
      obtain ⟨y,hy⟩ := h u hu
      apply mem_filter.mpr
      refine ⟨mem_univ _,(y:ZMod p),?_⟩
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
        congrArg (fun v : ℕ => (v:ZMod p)) hy
    have bound := (card_image_of_injOn inj).symm.le.trans (card_le_card sub)
    have lim := capacity inert two (2*(s:ZMod p))
    rw [ZMod.card] at lim
    change 2*V.card≤_ at lim
    omega
  next => exact ambient

theorem finite_sieve {A : Finset ℕ} {s N h : ℕ} (pos : 0<N) (inside : A⊆Icc N (N+h)) (Q : ℕ) :
    ((pairs A s).card:ℝ)^2*testMass cap Q ≤
      ((pairs A s).card:ℝ)^2*log (window N h)+((pairs A s).card:ℝ)*primeLogSum Q := by
  obtain ⟨a,T,small,count,hit⟩ := normalized (s := s) pos inside
  have H := larger_inequality (Q := Q) T small cap (fun _ hp => cap_pos (Nat.prime_of_mem_primesLE hp))
    (fun _ hp => allowed hit (Nat.prime_of_mem_primesLE hp))
  simpa only [count] using H

end Green60CircleLargerSieve

#print axioms Green60CircleLargerSieve.finite_sieve
