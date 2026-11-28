import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic

/-! Fibres of the rational two-reciprocal sum are controlled by the divisors of the squared denominator. -/
namespace Arxiv.«2501.03234».ThetaReciprocalPairFibres
open Finset
noncomputable section

def representations (s : Finset ℕ) (r b : ℕ) :=
  (s ×ˢ s).filter fun v => r*v.1*v.2=b*(v.1+v.2)

theorem factor {r b x y : ℕ} (hb : 0<b) (hx : 0<x) (hy : 0<y)
    (h : r*x*y=b*(x+y)) : b<r*x ∧ b<r*y ∧ (r*x-b)*(r*y-b)=b^2 := by
  have X : b<r*x := by
    by_contra! hh
    have H := Nat.mul_le_mul_right y hh
    nlinarith only [H,h,Nat.mul_pos hb hx]
  have Y : b<r*y := by
    by_contra! hh
    have H := Nat.mul_le_mul_right x hh
    nlinarith only [H,h,Nat.mul_pos hb hy]
  refine ⟨X,Y,?_⟩
  zify [X.le,Y.le] at h ⊢
  linear_combination (r:ℤ)*h

theorem card (s : Finset ℕ) (hs : ∀ x∈s,0<x) {r b : ℕ} (hr : 0<r) (hb : 0<b) :
    (representations s r b).card≤(b^2).divisors.card := by
  let D := representations s r b
  have data (v : ℕ×ℕ) (hv : v∈D) : b<r*v.1 ∧ b<r*v.2 ∧ (r*v.1-b)*(r*v.2-b)=b^2 := by
    obtain ⟨hv,h⟩ := mem_filter.mp hv
    exact factor hb (hs _ (mem_product.mp hv).1) (hs _ (mem_product.mp hv).2) h
  apply card_le_card_of_injOn (fun v : ℕ×ℕ => r*v.1-b)
  · intro v hv
    exact Nat.mem_divisors.mpr ⟨⟨_,(data v hv).2.2.symm⟩,(pow_pos hb 2).ne'⟩
  · intro v hv w hw h
    have A := data v hv
    have B := data w hw
    dsimp at h
    have h₁ : r*v.1=r*w.1 := by omega
    have h' : (r*w.1-b)*(r*v.2-b)=(r*w.1-b)*(r*w.2-b) := by rw [←h,A.2.2,h,B.2.2]
    have hh := Nat.eq_of_mul_eq_mul_left (by omega : 0<r*w.1-b) h'
    have h₂ : r*v.2=r*w.2 := by omega
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hr h₁) (Nat.eq_of_mul_eq_mul_left hr h₂)

#print axioms factor
#print axioms card
end
end Arxiv.«2501.03234».ThetaReciprocalPairFibres
