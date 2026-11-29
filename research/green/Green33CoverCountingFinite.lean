import Green33CoverCountingOrder
import Green33CoverCountingCertificate
import Mathlib.Data.Nat.Choose.Bounds

/-! Cardinality bounds for all near-covering subsets of a fixed ambient group. -/
open Finset
open scoped Pointwise
namespace Green33CoverCounting

def eligible (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (k h : ℕ) :
    Finset (Finset G) := (univ.powersetCard k).filter fun A => (A+A)ᶜ.card≤h

noncomputable def fraction (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (k h : ℕ) : ℝ :=
  (eligible G k h).card / ((Fintype.card G).choose k : ℝ)

variable (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Finite count including every k-set in the uniform model. -/
theorem finite_enumeration (s r t m q h : ℕ)
    (apos : 0<s+r) (q4 : 4≤q) (mr : m≤r) (gap : s+r≤4*(r-m))
    (dense : Fintype.card G ≤ 8*((s+1).choose 2-surplus (Fintype.card G) (s+r) h))
    (fit : costBound (Fintype.card G) (s+r) h t ≤ 1/(q:ℝ)) :
    (eligible G (s+r) h).card*(s+r).factorial*q^m ≤
    (Fintype.card G)^s*(Fintype.card G)^t*(2*Fintype.card G)^r := by
  let W := possible (r:=r) q m (candidate (G:=G) (s:=s) (t:=t))
  let F := eligible G (s+r) h
  have sz (A : Finset G) (ha : A∈F) : A.card=s+r := (mem_powersetCard.mp (mem_filter.mp ha).1).2
  have accept (A : Finset G) (ha : A∈F) (e : (Fin s⊕Fin r)≃A) :
      (fun j => (e (.inr j)).val)∈W (fun i => (e (.inl i)).val) :=
    ordered_certificate A (sz A ha) (mem_filter.mp ha).2 e apos q4 mr gap dense fit
  exact (Nat.mul_le_mul_right _ (ordered_sets_bound F sz W accept)).trans
    (prefixes_count q m (by omega) (r:=r) (candidate (G:=G) (s:=s) (t:=t)))

private theorem denominator (n k : ℕ) (sparse : 2*k≤n) :
    n^k ≤ 2^k*(k.factorial*n.choose k) := by
  rw [←Nat.descFactorial_eq_factorial_mul_choose]
  calc
    _ ≤ (2*(n+1-k))^k := Nat.pow_le_pow_left (by omega) k
    _ = _ := mul_pow ..
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial n k)

/-- A relative count with an arbitrarily strong fixed exponential penalty
once the density and cost certificates hold. -/
theorem relative_count (k t b h : ℕ) (kb : 4≤k) (bs : 2≤b) (sparse : 2*k≤Fintype.card G)
    (dense : Fintype.card G ≤ 8*((k/2+1).choose 2-surplus (Fintype.card G) k h))
    (fit : costBound (Fintype.card G) k h t ≤ 1/((b^8:ℕ):ℝ)) :
    (eligible G k h).card*b^k ≤ (Fintype.card G).choose k*((Fintype.card G)^t*4^k) := by
  let n := Fintype.card G
  let s := k/2
  let r := k-s
  have eq : s+r=k := by dsimp [s,r]; omega
  have cap : k/4≤r := by dsimp [r,s]; omega
  have gap : s+r≤4*(r-k/4) := by dsimp [r,s]; omega
  have q4 : 4≤b^8 := (by decide : 4≤2^8).trans (Nat.pow_le_pow_left bs _)
  have full := finite_enumeration G s r t (k/4) (b^8) h (by omega) q4 cap gap (eq ▸ dense) (eq ▸ fit)
  rw [eq] at full
  let c := (eligible G k h).card
  have powB : b^k≤(b^8)^(k/4) := by rw [←pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have bd : c*k.factorial*b^k ≤ n^s*n^t*(2*n)^r := (Nat.mul_le_mul_left _ powB).trans full
  have small : n^s*n^t*(2*n)^r ≤ n^t*2^k*(2^k*(k.factorial*n.choose k)) := by
    calc
      _ = n^t*2^r*n^k := by rw [←eq,pow_add,mul_pow]; ring
      _ ≤ n^t*2^k*n^k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
      _ ≤ _ := Nat.mul_le_mul_left _ (denominator n k sparse)
  have final : (c*b^k)*k.factorial ≤ (n.choose k*(n^t*4^k))*k.factorial := by
    calc
      _ = c*k.factorial*b^k := by ring
      _ ≤ _ := bd.trans small
      _ = _ := by rw [show (4:ℕ)=2*2 by decide,mul_pow]; ring
  exact Nat.le_of_mul_le_mul_right final k.factorial_pos

#print axioms finite_enumeration
#print axioms relative_count
end Green33CoverCounting
