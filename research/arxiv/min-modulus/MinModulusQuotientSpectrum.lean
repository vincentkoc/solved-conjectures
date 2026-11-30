import MinModulusSaturatedQuotientBasis
/-! Every nontrivial character bounds the number of residue classes missed by the projected subset sums. -/
noncomputable section
open Finset
namespace Arxiv.«2607.08366».SubgroupPacking
variable {N : ℕ} [NeZero N]
variable {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]

theorem character_bound (χ : AddChar K ℂ) (y : K) : ‖χ y‖ ≤ 1 := by
  have E : (χ y)^(Fintype.card K)=1 := by rw [←χ.map_nsmul_eq_pow,card_nsmul_eq_zero,χ.map_zero_eq_one]
  have H := congrArg norm E
  rw [norm_pow,norm_one] at H
  by_contra! no
  exact (ne_of_gt (one_lt_pow₀ no (Fintype.card_ne_zero))) H

theorem product_expansion (E : Finset (G N)) (φ : G N →+ K) (χ : AddChar K ℂ) :
    ∏ x∈E,(1+χ (φ x)) = ∑ s∈E.powerset,χ (φ (subsetSum s)) := by
  have eval (s : Finset (G N)) : ∏ x∈s,χ (φ x)=χ (φ (subsetSum s)) := by
    induction s using Finset.induction_on with
    | empty => simp [subsetSum,χ.map_zero_eq_one]
    | insert x s h ih => simp only [prod_insert h,subsetSum,sum_insert h,map_add,χ.map_add_eq_mul];exact congrArg (χ (φ x)*·) ih
  rw [prod_one_add]
  exact sum_congr rfl (fun s _ => eval s)

theorem spectral_deficit {A B : Finset (G N)} (v : IsValidMod A) (ha : 0∈A) (sub : B ⊆ A.erase 0)
    (φ : G N →+ K) (inside : ∀ b∈B,φ b=0) (dense : kernelSize φ < 2*2^B.card)
    (χ : AddChar K ℂ) (nontrivial : χ ≠ 0) :
    ‖∏ x∈exterior A B,(1+χ (φ x))‖ ≤ ((Fintype.card K:ℝ)-2^(exterior A B).card) := by
  classical
  let E := exterior A B
  let U := E.powerset.image (fun s => φ (subsetSum s))
  have inj : Set.InjOn (fun s => φ (subsetSum s)) (E.powerset : Set (Finset (G N))) := by
    intro s hs t ht h
    exact congrArg Subtype.val (exterior_injective v ha sub φ inside dense (a₁:=⟨s,hs⟩) (a₂:=⟨t,ht⟩) h)
  have us : U.card=2^E.card := (card_image_of_injOn inj).trans (card_powerset E)
  have sumU : ∑ y∈U,χ y=∏ x∈E,(1+χ (φ x)) := by
    rw [product_expansion]
    exact sum_image (fun _ hs _ ht h => inj hs ht h)
  have zero : (∑ y∈Uᶜ,χ y)+(∑ y∈U,χ y)=0 := by
    rw [add_comm,Finset.sum_add_sum_compl,AddChar.sum_eq_zero_iff_ne_zero.mpr nontrivial]
  have E' : (∑ y∈U,χ y)= -(∑ y∈Uᶜ,χ y) := by linear_combination zero
  change ‖∏ x∈E,(1+χ (φ x))‖ ≤ _
  rw [←sumU,E',norm_neg]
  calc
    ‖∑ y∈Uᶜ,χ y‖ ≤ ∑ y∈Uᶜ,‖χ y‖ := norm_sum_le _ _
    _ ≤ ∑ _y∈Uᶜ,(1:ℝ) := sum_le_sum (fun y _ => character_bound χ y)
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_one,card_compl,Nat.cast_sub (card_le_univ U),us,Nat.cast_pow,Nat.cast_ofNat]

theorem saturated_character {A B : Finset (G N)} (v : IsValidMod A) (ha : 0∈A) (sub : B ⊆ A.erase 0)
    (φ : G N →+ K) (inside : ∀ b∈B,φ b=0) (dense : kernelSize φ < 2*2^B.card)
    (full : Fintype.card K=2^(exterior A B).card) (χ : AddChar K ℂ) (nontrivial : χ≠0) :
    ∃ x∈exterior A B,χ (φ x)= -1 := by
  classical
  have H := spectral_deficit v ha sub φ inside dense χ nontrivial
  rw [full,Nat.cast_pow,Nat.cast_ofNat,sub_self,norm_le_zero_iff] at H
  obtain ⟨x,hx,h⟩ := Finset.prod_eq_zero_iff.mp H
  exact ⟨x,hx,by linear_combination h⟩

#print axioms Arxiv.«2607.08366».SubgroupPacking.character_bound
#print axioms Arxiv.«2607.08366».SubgroupPacking.product_expansion
#print axioms Arxiv.«2607.08366».SubgroupPacking.spectral_deficit
#print axioms Arxiv.«2607.08366».SubgroupPacking.saturated_character
end Arxiv.«2607.08366».SubgroupPacking
