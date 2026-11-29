import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic

/-! Shifting the floor sum on a reduced rational rotation grid by one mesh unit adds one. -/
noncomputable section
open Finset
namespace Arxiv.«2501.03234».ThetaHardyRotationGrid

def floors (q : ℚ) (x : ℝ) : ℤ := ∑ j∈range q.den,⌊x+j*(q:ℝ)⌋

def shift (F : ℝ → ℤ) (h : ℝ) (k : ℤ) := ∀ x,F (x+h)=F x+k

lemma add {F : ℝ → ℤ} {a b : ℝ} {u v : ℤ} (A : shift F a u) (B : shift F b v) :
    shift F (a+b) (u+v) := by
  intro x
  rw [←add_assoc,B,A,add_assoc]

lemma scale_nat {F : ℝ → ℤ} {a : ℝ} {u : ℤ} (A : shift F a u) (n : ℕ) :
    shift F (n*a) (n*u) := by
  induction n with
  | zero => simp [shift]
  | succ n ih => simpa [add_mul] using add ih A

lemma scale_int {F : ℝ → ℤ} {a : ℝ} {u : ℤ} (A : shift F a u) (n : ℤ) :
    shift F (n*a) (n*u) := by
  cases n with
  | ofNat n => exact scale_nat A n
  | negSucc n =>
    intro x
    have h := scale_nat A (n+1) (x+((Int.negSucc n:ℤ):ℝ)*a)
    have e : x+((Int.negSucc n:ℤ):ℝ)*a+(n+1:ℕ)*a=x := by push_cast;ring
    rw [e] at h
    push_cast at h ⊢
    have z : Int.negSucc n= -((n:ℤ)+1) := rfl
    rw [z]
    linarith only [h]

lemma integers (q : ℚ) (n : ℤ) : shift (floors q) n (q.den*n) := by
  intro x
  unfold floors
  simp_rw [show ∀ j : ℕ,x+n+j*(q:ℝ)=x+j*(q:ℝ)+n from fun j => by ring,Int.floor_add_intCast]
  simp [sum_add_distrib]

lemma step (q : ℚ) : shift (floors q) q q.num := by
  intro x
  let f (j : ℕ) : ℤ := ⌊x+j*(q:ℝ)⌋
  have e := sum_range_succ' f q.den
  rw [sum_range_succ] at e
  have d : (q.den:ℝ)*(q:ℝ)=q.num := by rw [Rat.cast_def];field_simp [q.den_nz]
  have en : f q.den=f 0+q.num := by simp [f,d,Int.floor_add_intCast]
  have eq (j : ℕ) : ⌊x+q+j*(q:ℝ)⌋=f (j+1) := by
    unfold f;push_cast;ring_nf
  unfold floors
  simp_rw [eq]
  change (∑ j∈range q.den,f (j+1))=(∑ j∈range q.den,f j)+q.num
  linarith only [e,en]

theorem mesh (q : ℚ) : shift (floors q) (1/(q.den:ℝ)) 1 := by
  have cp : IsCoprime q.num (q.den:ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr q.reduced
  obtain ⟨m,n,bez⟩ := cp
  have v := add (scale_int (step q) m) (integers q n)
  have d : (m:ℝ)*(q:ℝ)+n=1/(q.den:ℝ) := by
    have realbez : (m:ℝ)*q.num+n*q.den=1 := by exact_mod_cast bez
    rw [Rat.cast_def];field_simp [q.den_nz];linarith only [realbez]
  rw [d,show m*q.num+(q.den:ℤ)*n=1 by linarith only [bez]] at v
  exact v

end Arxiv.«2501.03234».ThetaHardyRotationGrid
#print axioms Arxiv.«2501.03234».ThetaHardyRotationGrid.mesh
