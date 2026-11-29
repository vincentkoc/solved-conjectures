import Erdos722CriticalSphereDecay

/-! Bounds for all other common blocks, and for those which meet the forced target block. -/
namespace Erdos722.PoissonOverlap
open Finset Equiv GlobalOverlap
noncomputable section

def rankTail {X : Type*} [DecidableEq X] (W : Finset (Finset X)) (B : Finset X) (lo : ℕ) :=
  (W.erase B).filter fun H => lo≤(H∩B).card

private theorem small_intersection {v t k : ℕ} {T : Finset (Finset (Fin v))}
    (e : T.IsBlockDesign t k) {H B : Finset (Fin v)} (h : H∈T) (b : B∈T) (ne : H≠B) :
    (H∩B).card<t := by
  by_contra! large
  obtain ⟨I,sub,sz⟩ := exists_subset_card_eq large
  obtain ⟨P,_,unique⟩ := e.2 I sz
  exact ne ((unique H ⟨h,sub.trans inter_subset_left⟩).trans (unique B ⟨b,sub.trans inter_subset_right⟩).symm)

theorem tail_partition {v t k : ℕ} {T W : Finset (Finset (Fin v))} (e : T.IsBlockDesign t k)
    (tk : t≤k) (sub : W⊆T) {B : Finset (Fin v)} (b : B∈T) (lo : ℕ) :
    (rankTail W B lo).card=∑ i∈Ico lo t,(neighbors W B i).card := by
  let R := rankTail W B lo
  have inside (H) (hH : H∈R) : (H∩B).card∈Ico lo t := by
    obtain ⟨mem,low⟩ := mem_filter.mp hH
    obtain ⟨ne,w⟩ := mem_erase.mp mem
    exact mem_Ico.mpr ⟨low,small_intersection e (sub w) b ne⟩
  rw [card_eq_sum_card_fiberwise inside]
  apply sum_congr rfl
  intro i hi
  apply congrArg card
  ext H
  constructor
  · intro h
    obtain ⟨mem,rk⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨(mem_erase.mp (mem_filter.mp mem).1).2,rk⟩
  · intro h
    obtain ⟨w,rk⟩ := mem_filter.mp h
    have lt := (mem_Ico.mp hi).2
    have ne : H≠B := by
      rintro rfl
      rw [inter_self,e.1 H b] at rk
      omega
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨ne,w⟩,rk.symm ▸ (mem_Ico.mp hi).1⟩,rk⟩

theorem critical_tail_bound {v t : ℕ} {D T : Finset (Finset (Fin v))}
    (d : D.IsBlockDesign t (2*t)) (e : T.IsBlockDesign t (2*t)) {A B : Finset (Fin v)}
    (a : A∈D) (b : B∈T) (ht : 0<t) (large : 4*(2*t)≤v) (lo : ℕ) :
    v^lo*(∑ g∈imageFibre A B,(rankTail (winners D T g) B lo).card) ≤
      (∑ i∈Ico lo t,(2*t).choose i*2^(2*t-i)*(2*t-i).factorial)*(imageFibre A B).card := by
  have part (g : Perm (Fin v)) := tail_partition e (by omega) (W:=winners D T g) inter_subset_right b lo
  simp_rw [part]
  rw [sum_comm,mul_sum,sum_mul]
  apply sum_le_sum
  intro i hi
  have pow := Nat.pow_le_pow_right (by omega : 0<v) (mem_Ico.mp hi).1
  exact (Nat.mul_le_mul_right _ pow).trans (conditional_rank_decay d e a b (mem_Ico.mp hi).2.le large)

#print axioms rankTail
#print axioms tail_partition
#print axioms critical_tail_bound
end
end Erdos722.PoissonOverlap
