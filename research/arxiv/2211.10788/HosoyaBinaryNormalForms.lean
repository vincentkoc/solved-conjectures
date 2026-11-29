import Mathlib

/-! Normal forms for second-order recurrence sequences after the first two terms. -/
namespace Arxiv.«2211.10788».HosoyaRecurrenceProducts
open Polynomial
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

def OneFrequency (f : ℕ → K) : Prop :=
  ∃ a : K, a≠0 ∧ ∃ p : K[X], ∀ n : ℕ, f n=p.eval (n:K)*a^n

def TwoFrequencies (t s : K) (f : ℕ → K) : Prop :=
  ∃ a b A B : K, a≠0 ∧ b≠0 ∧ a≠b ∧ A≠0 ∧ B≠0 ∧
    a+b=t ∧ a*b= -s ∧ ∀ n : ℕ, f n=A*a^n+B*b^n

omit [CharZero K] in
private theorem geom_form {a A : K} {f : ℕ → K} (ha : a≠0)
    (h : ∀ n, f n=A*a^n) : OneFrequency f :=
  ⟨a,ha,C A, fun n => by simpa using h n⟩

omit [CharZero K] in
private theorem identify {f g : ℕ → K} {t s : K} (f0 : f 0=g 0) (f1 : f 1=g 1)
    (hf : ∀ n, f (n+2)=t*f (n+1)+s*f n)
    (hg : ∀ n, g (n+2)=t*g (n+1)+s*g n) : ∀ n, f n=g n := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => exact f0
  | one => exact f1
  | more n h0 h1 => rw [hf,h0,h1,←hg]

omit [CharZero K] in
private theorem pair_form {f : ℕ → K} {t s a b : K}
    (hf : ∀ n, f (n+2)=t*f (n+1)+s*f n) (ha : a≠0) (hb : b≠0) (ab : a≠b)
    (tr : a+b=t) (det : a*b= -s) : OneFrequency f ∨ TwoFrequencies t s f := by
  let A := (f 1-b*f 0)/(a-b)
  let B := f 0-A
  have first : f 0=A*a^0+B*b^0 := by dsimp [B]; ring
  have next : f 1=A*a^1+B*b^1 := by dsimp [B,A]; field_simp [sub_ne_zero.mpr ab]; ring
  have run : ∀ n, f n=A*a^n+B*b^n := by
    apply identify (g:=fun n => A*a^n+B*b^n) first next hf
    intro n
    rw [←tr,show s= -(a*b) by rw [det,neg_neg]]
    simp only [pow_add,pow_one]
    ring
  by_cases za : A=0
  · exact Or.inl (geom_form hb (fun n => by simpa [za] using run n))
  by_cases zb : B=0
  · exact Or.inl (geom_form ha (fun n => by simpa [zb] using run n))
  exact Or.inr ⟨a,b,A,B,ha,hb,ab,za,zb,tr,det,run⟩

private theorem double_form {f : ℕ → K} {t s a : K}
    (hf : ∀ n, f (n+2)=t*f (n+1)+s*f n) (ha : a≠0)
    (tr : a+a=t) (det : a*a= -s) : OneFrequency f := by
  let B := f 1/a-f 0
  let p : K[X] := C (f 0)+C B*X
  refine ⟨a,ha,p,?_⟩
  refine identify (g:=fun n : ℕ => p.eval (n:K)*a^n) ?_ ?_ hf ?_
  · simp [p]
  · simp [p,B,ha]
  · intro n
    rw [←tr,show s= -(a*a) by rw [det,neg_neg]]
    simp only [p,eval_add,eval_mul,eval_C,eval_X,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,pow_add,pow_one]
    ring

theorem spectrum_of_binary [IsAlgClosed K] {f : ℕ → K} {t s : K}
    (hf : ∀ n, f (n+2)=t*f (n+1)+s*f n) :
    OneFrequency (fun n => f (n+2)) ∨ TwoFrequencies t s (fun n => f (n+2)) := by
  by_cases zs : s=0
  · left
    by_cases zt : t=0
    · exact geom_form (a:=1) one_ne_zero (A:=0) fun n => by simp [hf n,zt,zs]
    · apply geom_form (A:=f 2) zt
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [hf (n+1),zs,zero_mul,add_zero,show n+1+1=n+2 by omega,ih,pow_succ]
        ring
  have shifted (n : ℕ) : f (n+2+2)=t*f (n+1+2)+s*f (n+2) := hf (n+2)
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (t^2+4*s) (by decide : 0<2)
  let a := (t+z)/2
  let b := (t-z)/2
  have tr : a+b=t := by dsimp [a,b]; ring
  have det : a*b= -s := by dsimp [a,b]; linear_combination (-1/4)*hz
  have pr : a*b≠0 := det.trans_ne (neg_ne_zero.mpr zs)
  by_cases e : a=b
  · rw [←e] at tr det
    exact Or.inl (double_form (f:=fun n => f (n+2)) shifted (left_ne_zero_of_mul pr) tr det)
  exact pair_form (f:=fun n => f (n+2)) shifted (left_ne_zero_of_mul pr) (right_ne_zero_of_mul pr) e tr det

#print axioms spectrum_of_binary
end
end Arxiv.«2211.10788».HosoyaRecurrenceProducts
