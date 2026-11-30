import MinModulusQuotientFibers
/-! Finite-quotient packing and the strengthened bound from a dense subgroup slice. -/
noncomputable section
open Finset
namespace Arxiv.«2607.08366».SubgroupPacking
variable {N : ℕ} [NeZero N]
variable {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]

theorem packing {A B : Finset (G N)} (v : IsValidMod A) (ha : 0∈A) (sub : B ⊆ A.erase 0)
    (φ : G N →+ K) (inside : ∀ b∈B,φ b=0) :
    2^(exterior A B).card ≤ Fintype.card K*(kernelSize φ/2^B.card) := by
  classical
  let E := exterior A B
  have point (y : K) : (fiber φ E y).card ≤ kernelSize φ/2^B.card := by
    apply (Nat.le_div_iff_mul_le (pow_pos (by decide) _)).mpr
    simpa only [Nat.mul_comm] using fiber_bound v ha sub φ inside y
  have total : E.powerset.card = ∑ y : K,(fiber φ E y).card :=
    card_eq_sum_card_fiberwise (f:=fun s => φ (subsetSum s)) (fun _ _ => mem_univ _)
  rw [card_powerset] at total
  change 2^E.card ≤ _
  rw [total]
  simpa only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] using sum_le_sum (s:=univ) (fun y _ => point y)

theorem size_eq (φ : G N →+ K) (surj : Function.Surjective φ) :
    N=Fintype.card K*kernelSize φ := by
  classical
  have same (y : K) : ((univ : Finset (G N)).filter (fun x => φ x=y)).card=kernelSize φ := by
    obtain ⟨b,rfl⟩ := surj y
    apply card_bij (fun x _ => x-b)
    · intro x h
      exact mem_filter.mpr ⟨mem_univ _,by rw [map_sub,(mem_filter.mp h).2,sub_self]⟩
    · intro x _ z _ h
      exact sub_left_inj.mp h
    · intro x h
      exact ⟨x+b,mem_filter.mpr ⟨mem_univ _,by rw [map_add,(mem_filter.mp h).2,zero_add]⟩,add_sub_cancel_right ..⟩
  have H := card_eq_sum_card_fiberwise (s:=(univ : Finset (G N))) (t:=(univ : Finset K)) (f:=φ)
    (fun _ _ => mem_univ _)
  simpa only [G,card_univ,ZMod.card,same,sum_const,nsmul_eq_mul,Nat.cast_id] using H

theorem dense_slice {A B : Finset (G N)} (v : IsValidMod A) (ha : 0∈A) (sub : B ⊆ A.erase 0)
    (φ : G N →+ K) (surj : Function.Surjective φ) (inside : ∀ b∈B,φ b=0)
    (dense : kernelSize φ < 2*2^B.card) :
    kernelSize φ*2^(A.card-1-B.card) ≤ N := by
  have small : kernelSize φ/2^B.card ≤ 1 := by
    have lt := (Nat.div_lt_iff_lt_mul (pow_pos (by decide : 0<2) _)).mpr dense
    omega
  have bound := (packing v ha sub φ inside).trans (Nat.mul_le_mul_left (Fintype.card K) small)
  rw [Nat.mul_one] at bound
  have E : (exterior A B).card=A.card-1-B.card := by rw [exterior,card_sdiff_of_subset sub,card_erase_of_mem ha]
  rw [E] at bound
  calc
    _ ≤ kernelSize φ*Fintype.card K := Nat.mul_le_mul_left _ bound
    _ = N := (Nat.mul_comm ..).trans (size_eq φ surj).symm

#print axioms Arxiv.«2607.08366».SubgroupPacking.packing
#print axioms Arxiv.«2607.08366».SubgroupPacking.size_eq
#print axioms Arxiv.«2607.08366».SubgroupPacking.dense_slice
end Arxiv.«2607.08366».SubgroupPacking
