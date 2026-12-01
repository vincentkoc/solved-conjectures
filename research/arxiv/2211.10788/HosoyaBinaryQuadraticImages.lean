import HosoyaNormCRTProfiles

/-! Positive diagonal binary forms on any nonconstant nonnegative affine
progression are surjective at all but finitely many prime moduli. -/
namespace Arxiv.«2211.10788».FormIndexSupport
open Polynomial

def quadraticIndex (a b r d : ℕ) (x : Bool → ℕ) := r+d*(a*x false^2+b*x true^2)

theorem quadratic_compatible (a b r d : ℕ) : Compatible (quadraticIndex a b r d) := by
  intro m x y h
  exact (((((h false).pow 2).mul_left a).add (((h true).pow 2).mul_left b)).mul_left d).add_left r

theorem quadratic_onto {a b r d p : ℕ} (ap : 0 < a) (bp : 0 < b) (dp : 0 < d)
    (pr : p.Prime) (big : max 2 (max a (max b d)) < p) (n : ℕ) :
    Represents (quadraticIndex a b r d) p n := by
  let : Fact p.Prime := ⟨pr⟩
  have gt : 2 < p ∧ a < p ∧ b < p ∧ d < p := by simpa only [max_lt_iff,and_assoc] using big
  have unit {c : ℕ} (cp : 0 < c) (lo : c < p) : (c : ZMod p) ≠ 0 :=
    (ZMod.natCast_eq_zero_iff ..).not.mpr (Nat.not_dvd_of_pos_of_lt cp lo)
  let target : ZMod p := (n-r)/(d:ZMod p)
  let f : (ZMod p)[X] := C (a : ZMod p)*X^2
  let g : (ZMod p)[X] := C (b : ZMod p)*X^2-C target
  have degA : f.degree=2 := by
    rw [show f=C (a:ZMod p)*X^2 from rfl,degree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr (unit ap gt.2.1)),degree_X_pow]
    rfl
  have degB : (C (b:ZMod p)*X^2).degree=2 := by
    rw [degree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr (unit bp gt.2.2.1)),degree_X_pow]
    rfl
  have degG : g.degree=2 := by
    change (C (b:ZMod p)*X^2-C target).degree=2
    rw [degree_sub_C (by rw [degB];decide),degB]
  obtain ⟨x,y,h⟩ := FiniteField.exists_root_sum_quadratic degA degG (by rw [ZMod.card];exact Nat.odd_iff.mp (pr.odd_of_ne_two (by omega)))
  have eq : (a:ZMod p)*x^2 + (b:ZMod p)*y^2=target := by
    simp only [f,g,eval_mul,eval_C,eval_X,eval_pow,eval_sub] at h
    linear_combination h
  refine ⟨fun t => if t then y.val else x.val,(ZMod.natCast_eq_natCast_iff ..).mp ?_⟩
  change ((r+d*(a*x.val^2+b*y.val^2):ℕ):ZMod p)=n
  push_cast
  rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,eq]
  dsimp [target]
  field_simp [unit dp gt.2.2.2]
  ring

#print axioms quadratic_compatible
#print axioms quadratic_onto
end Arxiv.«2211.10788».FormIndexSupport
