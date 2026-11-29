import ThetaSubtractivePrefixCost
import Mathlib.NumberTheory.Harmonic.Bounds

/-! A telescoping count for the total subtractive height at one denominator. -/
namespace Arxiv.«2501.03234».ThetaSubtractiveStates
open Finset ThetaSubtractivePrefixCost

abbrev Node := (ℕ × ℕ) × (ℕ × ℕ)
def value (z : Node) := z.2.1*z.1.1+z.2.2*z.1.2
def cost (z : Node) := height z.1.1 z.1.2
def states (p : ℕ) : Finset Node :=
  ((Icc 1 p ×ˢ Icc 1 p) ×ˢ (Icc 1 p ×ˢ Icc 1 p)).filter fun z => value z=p

theorem mem_states {p a b c d : ℕ} : ((a,b),(c,d)) ∈ states p ↔
    0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ c*a+d*b=p := by
  constructor
  · intro h
    obtain ⟨hs,he⟩ := Finset.mem_filter.mp h
    obtain ⟨hab,hcd⟩ := Finset.mem_product.mp hs
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    obtain ⟨hc,hd⟩ := Finset.mem_product.mp hcd
    exact ⟨(mem_Icc.mp ha).1,(mem_Icc.mp hb).1,(mem_Icc.mp hc).1,(mem_Icc.mp hd).1,he⟩
  · rintro ⟨ha,hb,hc,hd,he⟩
    have h₁ := Nat.le_mul_of_pos_left a hc
    have h₂ := Nat.le_mul_of_pos_left b hd
    have h₃ := Nat.le_mul_of_pos_right c ha
    have h₄ := Nat.le_mul_of_pos_right d hb
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨ha,show a ≤ p by omega⟩,mem_Icc.mpr ⟨hb,show b ≤ p by omega⟩⟩,
      mem_product.mpr ⟨mem_Icc.mpr ⟨hc,show c ≤ p by omega⟩,mem_Icc.mpr ⟨hd,show d ≤ p by omega⟩⟩⟩,he⟩

def advance (z : Node) : Node := let ((a,b),(c,d)) := z
  if a<b then ((a,b-a),(c+d,d)) else ((a-b,b),(c,c+d))

def before (z : Node) : Node := let ((a,b),(c,d)) := z
  if d<c then ((a,a+b),(c-d,d)) else ((a+b,b),(c,d-c))

def active (p : ℕ) := (states p).filter fun z => z.1.1 ≠ z.1.2
def heads (p : ℕ) := (states p).filter fun z => z.2.1=z.2.2
def rest (p : ℕ) := (states p).filter fun z => ¬z.2.1=z.2.2

theorem transition {p : ℕ} {z : Node} (hz : z ∈ active p) :
    advance z ∈ rest p ∧ before (advance z)=z ∧ cost z=1+cost (advance z) := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := z
  obtain ⟨hs,hne⟩ := mem_filter.mp hz
  obtain ⟨ha,hb,hc,hd,hp⟩ := mem_states.mp hs
  change a ≠ b at hne
  by_cases h : a<b
  · simp only [advance,if_pos h]
    have he := Nat.sub_add_cancel h.le
    have hs := Nat.mul_sub_left_distrib d b a
    have hl := Nat.mul_le_mul_left d h.le
    have hx : (c+d)*a+d*(b-a)=p := by nlinarith only [hp,congrArg (d*·) he]
    refine ⟨mem_filter.mpr ⟨mem_states.mpr ⟨ha,by omega,by omega,hd,hx⟩,by change ¬c+d=d; omega⟩,?_,?_⟩
    · simp [before,show d<c+d by omega]; omega
    · exact up ha h
  · have hb' : b<a := by omega
    simp only [advance,if_neg h]
    have he := Nat.sub_add_cancel hb'.le
    have hx : c*(a-b)+(c+d)*b=p := by nlinarith only [hp,congrArg (c*·) he]
    refine ⟨mem_filter.mpr ⟨mem_states.mpr ⟨by omega,hb,hc,by omega,hx⟩,by change ¬c=c+d; omega⟩,?_,?_⟩
    · simp [before,show ¬c+d<c by omega]; omega
    · exact down hb hb'

theorem charge (p : ℕ) : ∑ z ∈ heads p, cost z ≤ (states p).card := by
  have hi : Set.InjOn advance (active p) := by
    intro a ha b hb h
    simpa only [(transition ha).2.1,(transition hb).2.1] using congrArg before h
  have hsub : (active p).image advance ⊆ rest p := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact (transition hz).1
  have hnext : ∑ z ∈ active p, cost (advance z) ≤ ∑ z ∈ rest p, cost z := by
    rw [← sum_image (f:=cost) hi]
    exact sum_le_sum_of_subset hsub
  have hstep (z) (hz : z ∈ states p) : cost z =
      1+(if z.1.1 ≠ z.1.2 then cost (advance z) else 0) := by
    by_cases h : z.1.1 ≠ z.1.2
    · simpa [h] using (transition (mem_filter.mpr ⟨hz,h⟩ : z ∈ active p)).2.2
    · obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := z
      change ¬a ≠ b at h
      obtain rfl : a=b := not_not.mp h
      simp [cost,equal (mem_states.mp hz).1]
  have hcost : ∑ z ∈ states p, cost z=(states p).card+∑ z ∈ active p, cost (advance z) := by
    rw [sum_congr rfl hstep,sum_add_distrib]
    simp [active,sum_filter]
  have hparts : (∑ z ∈ heads p, cost z)+(∑ z ∈ rest p, cost z)=∑ z ∈ states p, cost z :=
    sum_filter_add_sum_filter_not _ _ _
  omega

theorem total (p : ℕ) :
    ∑ a ∈ Ico 1 p, height a p ≤ p+(states p).card := by
  let f (a : ℕ) : Node := ((a,p-a),(1,1))
  have hsub : (Ico 1 p).image f ⊆ heads p := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp ha
    exact mem_filter.mpr ⟨mem_states.mpr ⟨h₁,by omega,by decide,by decide,by simp; omega⟩,rfl⟩
  have hi : Set.InjOn f (Ico 1 p) := by intro a _ b _ h; exact congrArg (fun z : Node => z.1.1) h
  have h := (sum_le_sum_of_subset (f:=cost) hsub).trans (charge p)
  rw [sum_image hi] at h
  have he (a : ℕ) (ha : a ∈ Ico 1 p) : height a p=1+cost (f a) :=
    up (mem_Ico.mp ha).1 (mem_Ico.mp ha).2
  rw [sum_congr rfl he,sum_add_distrib]
  simp only [sum_const,smul_eq_mul,mul_one,Nat.card_Ico]
  omega

#print axioms charge
#print axioms total
end Arxiv.«2501.03234».ThetaSubtractiveStates
