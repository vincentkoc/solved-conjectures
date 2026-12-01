import Mathlib

/-! The two roots of the primitive binary quadratic form of discriminant five. -/
namespace Arxiv.«2211.10788».PrimeApproximation
open Real

def orient (lower : Bool) : ℤ := if lower then 1 else -1
noncomputable def slope (lower : Bool) : ℝ := (7+(orient lower:ℝ)*sqrt 5)/22
def coordinate (lower : Bool) (p : ℕ) (a : ℤ) := orient lower*(22*a-7*p)
def form (p : ℕ) (a : ℤ) : ℤ := 11*a^2-7*p*a+p^2
noncomputable def closest (lower : Bool) (p : ℕ) := round (slope lower*p)
noncomputable def score (lower : Bool) (p : ℕ) : ℝ :=
  p*|(closest lower p:ℝ)-slope lower*p|

theorem coordinate_square (lower : Bool) (p : ℕ) (a : ℤ) :
    (coordinate lower p a)^2-5*(p:ℤ)^2=44*form p a := by
  cases lower <;> simp [coordinate,orient,form] <;> ring

theorem coordinate_error (lower : Bool) (p : ℕ) (a : ℤ) :
    (coordinate lower p a:ℝ)-sqrt 5*p=22*(orient lower:ℝ)*((a:ℝ)-slope lower*p) := by
  cases lower <;> simp [coordinate,orient,slope] <;> ring

theorem form_identity (lower : Bool) (p : ℕ) (a : ℤ) :
    (form p a:ℝ)=11*((a:ℝ)-slope lower*p)^2+
      (orient lower:ℝ)*sqrt 5*p*((a:ℝ)-slope lower*p) := by
  have sq:=Real.sq_sqrt (by norm_num : 0≤(5:ℝ))
  cases lower <;> simp [form,orient,slope] <;> linear_combination (norm:=ring) ((p:ℝ)^2/44)*sq

theorem norm_gap {p : ℕ} (odd : Odd p) (a : ℤ) :
    |form p a|=1 ∨ 5≤|form p a| := by
  have mo : form p a%5=0 ∨ form p a%5=1 ∨ form p a%5=4 := by
    have q : form p a%5=(((p:ℤ)-a)^2)%5 := by unfold form;ring_nf;omega
    rw [q, sq, Int.mul_emod]
    have l:=Int.emod_nonneg ((p:ℤ)-a) (by decide : (5:ℤ)≠0)
    have h:=Int.emod_lt_of_pos ((p:ℤ)-a) (by decide : (0:ℤ)<5)
    generalize ((p:ℤ)-a)%5=z at *
    interval_cases z <;> decide
  obtain ⟨k,hk⟩:=odd
  have two : form p a%2=1 := by
    rcases Int.even_or_odd a with ⟨v,rfl⟩|⟨v,rfl⟩ <;>
      rw [hk] <;> simp only [form,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] <;> ring_nf <;> omega
  rcases abs_cases (form p a) with h|h <;> omega

#print axioms norm_gap
end Arxiv.«2211.10788».PrimeApproximation
