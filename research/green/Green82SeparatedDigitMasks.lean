import Mathlib

/-! # Adding a separated digit to a finite mask -/

open Polynomial

namespace Green82SeparatedDigitMasks

def append (B : Finset ℕ) (r d : ℕ) : Finset ℕ :=
  (B ×ˢ Finset.range r).image (fun z => z.1+d*z.2)

theorem injective_on {B : Finset ℕ} {r d : ℕ} (h : ∀ b ∈ B, b<d) :
    Set.InjOn (fun z : ℕ×ℕ => z.1+d*z.2) (↑(B ×ˢ Finset.range r)) := by
  rintro ⟨a,i⟩ h₁ ⟨b,j⟩ h₂ he
  obtain ⟨ha,_⟩ := Finset.mem_product.1 h₁
  obtain ⟨hb,_⟩ := Finset.mem_product.1 h₂
  change a+d*i=b+d*j at he
  have hab := congrArg (fun n => n%d) he
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (h _ ha),Nat.mod_eq_of_lt (h _ hb)] at hab
  subst b
  have hij := Nat.eq_of_mul_eq_mul_left (show 0<d by have := h _ ha; omega) (Nat.add_left_cancel he)
  exact Prod.ext rfl hij

theorem card_append {B : Finset ℕ} {r d : ℕ} (h : ∀ b ∈ B, b<d) :
    (append B r d).card = B.card*r := by
  rw [append,Finset.card_image_of_injOn (injective_on h),Finset.card_product,Finset.card_range]

theorem bounded {B : Finset ℕ} {r d W : ℕ} (h : ∀ b ∈ B, b≤W) :
    ∀ z ∈ append B r d, z≤W+d*(r-1) := by
  intro z hz
  obtain ⟨⟨b,i⟩,hm,rfl⟩ := Finset.mem_image.1 hz
  obtain ⟨hb,hi⟩ := Finset.mem_product.1 hm
  have := Finset.mem_range.1 hi
  exact Nat.add_le_add (h _ hb) (Nat.mul_le_mul_left d (by omega))

theorem reflected {B : Finset ℕ} {r d W : ℕ} (hb : ∀ b ∈ B, b≤W)
    (hs : ∀ b ∈ B, W-b ∈ B) :
    ∀ z ∈ append B r d, (W+d*(r-1))-z ∈ append B r d := by
  intro z hz
  obtain ⟨⟨b,i⟩,hm,rfl⟩ := Finset.mem_image.1 hz
  obtain ⟨hm,hi⟩ := Finset.mem_product.1 hm
  have hr := Finset.mem_range.1 hi
  refine Finset.mem_image.2 ⟨(W-b,r-1-i),Finset.mem_product.2 ⟨hs b hm,Finset.mem_range.2 (by omega)⟩,?_⟩
  change W-b+d*(r-1-i)=W+d*(r-1)-(b+d*i)
  rw [Nat.mul_sub]
  have h₁ := hb b hm
  have h₂ := Nat.mul_le_mul_left d (show i ≤ r-1 by omega)
  omega

noncomputable def poly (B : Finset ℕ) : ℤ[X] := ∑ b ∈ B, X^b

theorem poly_append {B : Finset ℕ} {r d : ℕ} (h : ∀ b ∈ B, b<d) :
    poly (append B r d) = poly B * ∑ i ∈ Finset.range r, (X:ℤ[X])^(d*i) := by
  simp only [poly,append,Finset.sum_image (injective_on h),Finset.sum_product,Finset.sum_mul,
    Finset.mul_sum,pow_add]
  exact Finset.sum_comm

#print axioms poly_append
end Green82SeparatedDigitMasks
