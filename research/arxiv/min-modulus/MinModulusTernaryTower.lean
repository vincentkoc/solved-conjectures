import MinModulusTernaryDeficit
import MinModulusCrowdedCosets
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
/-! A second quotient of order three measures the number of missing residues in a dense slice. -/
noncomputable section
open Finset
namespace Arxiv.«2607.08366».SubgroupPacking
variable {N : ℕ} [NeZero N]
variable {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]

theorem ternary_quotient {A B : Finset (G N)} (v : IsValidMod A) (ha : 0∈A)
    (sub : B ⊆ A.erase 0) (φ : G N →+ K) (inside : ∀ b∈B,φ b=0)
    (dense : kernelSize φ < 2*2^B.card) (ψ : K →+ ZMod 3) (onto : Function.Surjective ψ) :
    2^(exterior A B).card + 2^((exterior A B).filter fun x => ψ (φ x)=0).card ≤ Fintype.card K := by
  classical
  let χ := (ZMod.stdAddChar (N:=3)).compAddMonoidHom ψ
  have ker (y : K) : χ y=1 ↔ ψ y=0 := by
    change ZMod.stdAddChar (ψ y)=1 ↔ _
    rw [← (ZMod.stdAddChar (N:=3)).map_zero_eq_one]
    exact ZMod.injective_stdAddChar.eq_iff
  have nt : χ ≠ 0 := by
    intro h
    obtain ⟨y,hy⟩ := onto 1
    have Z := (ker y).mp (by rw [h]; rfl)
    rw [hy] at Z
    exact one_ne_zero Z
  have cube (y : K) : (χ y)^3=1 := by
    change (ZMod.stdAddChar (ψ y))^3=1
    rw [← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,ZMod.natCast_self,zero_mul,
      AddChar.map_zero_eq_one]
  have H := ternary_deficit v ha sub φ inside dense χ nt cube
  simpa only [ker] using H

theorem tower_bound {A : Finset (G N)} (v : IsValidMod A) {a b : G N} (ha : a∈A) (hb : b∈A)
    (ne : a≠b) (φ : G N →+ K) (surj : Function.Surjective φ) (three : kernelSize φ=3)
    (same : φ a=φ b) (ψ : K →+ ZMod 3) (onto : Function.Surjective ψ) :
    3*(2^(A.card-2) + 2^((A.erase a |>.erase b).filter fun x => ψ (φ x)=ψ (φ a)).card) ≤ N := by
  classical
  let S := shifted A a
  let B : Finset (G N) := {b-a}
  have nb : b-a ≠ 0 := sub_ne_zero.mpr ne.symm
  have sb : B⊆S.erase 0 := by
    intro x hx
    obtain rfl := mem_singleton.mp hx
    exact mem_erase.mpr ⟨nb,mem_image.mpr ⟨b,hb,rfl⟩⟩
  have inner (x : G N) (hx : x∈B) : φ x=0 := by rw [mem_singleton.mp hx,map_sub,same,sub_self]
  have dense : kernelSize φ<2*2^B.card := by simp [B,three]
  have H := ternary_quotient (shift_valid v a) (zero_mem ha) sb φ inner dense ψ onto
  let D := (A.erase a).erase b
  have E : exterior S B=shifted D a := by
    ext x
    simp only [exterior,S,B,shifted,D,mem_sdiff,mem_erase,mem_image,mem_singleton]
    constructor
    · rintro ⟨⟨h0,y,hy,rfl⟩,hb'⟩
      refine ⟨y,⟨?_,?_,hy⟩,rfl⟩
      · exact fun eq => hb' (by rw [eq])
      · exact sub_ne_zero.mp h0
    · rintro ⟨y,⟨hyb,hya,hy⟩,rfl⟩
      exact ⟨⟨sub_ne_zero.mpr hya,⟨y,hy,rfl⟩⟩,fun eq => hyb (sub_left_inj.mp eq)⟩
  have count : (exterior S B).card=A.card-2 := by
    rw [E,shift_card]
    dsimp [D]
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,hb⟩),card_erase_of_mem ha]
    omega
  have filt : ((exterior S B).filter fun x => ψ (φ x)=0) =
      shifted (D.filter fun x => ψ (φ x)=ψ (φ a)) a := by
    rw [E]
    ext x
    simp only [shifted,mem_filter,mem_image]
    constructor
    · rintro ⟨⟨y,hy,rfl⟩,h⟩
      exact ⟨y,⟨hy,sub_eq_zero.mp (by simpa only [map_sub] using h)⟩,rfl⟩
    · rintro ⟨y,⟨hy,h⟩,rfl⟩
      exact ⟨⟨y,hy,rfl⟩,by rw [map_sub,map_sub,h,sub_self]⟩
  rw [count,filt,shift_card] at H
  calc
    _ ≤ 3*Fintype.card K := Nat.mul_le_mul_left 3 H
    _ = N := by rw [size_eq φ surj,three,Nat.mul_comm]

#print axioms Arxiv.«2607.08366».SubgroupPacking.ternary_quotient
#print axioms Arxiv.«2607.08366».SubgroupPacking.tower_bound
end Arxiv.«2607.08366».SubgroupPacking
