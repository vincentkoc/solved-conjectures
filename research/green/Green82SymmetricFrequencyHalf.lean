import Green82SeparatedDigitMasks
import Green82ReciprocalMask

/-! # Passing from an even symmetric digit set to positive integer frequencies -/

open Polynomial Green82ReciprocalMask Green82SeparatedDigitMasks

namespace Green82SymmetricFrequencyHalf

def low (B : Finset ℕ) (D : ℕ) := B.filter (fun x => x<D)

def high (B : Finset ℕ) (D : ℕ) := B.filter (fun x => D<x)

theorem disjoint (B : Finset ℕ) (D : ℕ) : Disjoint (low B D) (high B D) := by
  apply Finset.disjoint_left.2
  intro x hx hu
  exact (Finset.mem_filter.1 hx).2.not_gt (Finset.mem_filter.1 hu).2

theorem high_eq {B : Finset ℕ} {D : ℕ} (hb : ∀ x ∈ B, x≤2*D)
    (hs : ∀ x ∈ B, 2*D-x ∈ B) :
    high B D = (low B D).image (fun x => 2*D-x) := by
  ext x
  constructor
  · intro hx
    obtain ⟨hx,hg⟩ := Finset.mem_filter.1 hx
    have h := hb x hx
    exact Finset.mem_image.2 ⟨2*D-x,Finset.mem_filter.2 ⟨hs x hx,by omega⟩,by omega⟩
  · intro hx
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨hu,hl⟩ := Finset.mem_filter.1 hu
    exact Finset.mem_filter.2 ⟨hs u hu,by omega⟩

theorem reflected_inj (B : Finset ℕ) (D : ℕ) :
    Set.InjOn (fun x => 2*D-x) (↑(low B D)) := by
  intro x hx y hy h
  have := (Finset.mem_filter.1 hx).2
  have := (Finset.mem_filter.1 hy).2
  change 2*D-x=2*D-y at h
  omega

theorem partition {B : Finset ℕ} {D s : ℕ} (hb : ∀ x ∈ B, x≤2*D)
    (hs : ∀ x ∈ B, 2*D-x ∈ B) (hc : B.card=2*s) :
    B = low B D ∪ high B D ∧ (low B D).card=s := by
  classical
  have he : (high B D).card=(low B D).card := by
    rw [high_eq hb hs,Finset.card_image_of_injOn (reflected_inj B D)]
  have hd := Finset.card_union_of_disjoint (disjoint B D)
  have hm : B.erase D=low B D ∪ high B D := by
    ext x
    simp only [Finset.mem_erase,low,high,Finset.mem_union,Finset.mem_filter]
    grind
  have hnot : D ∉ B := by
    intro h
    have h' := Finset.card_erase_add_one h
    rw [hm,hd,he] at h'
    omega
  rw [Finset.erase_eq_of_notMem hnot] at hm
  exact ⟨hm,by rw [← hm,hc,he] at hd; omega⟩

def frequencies (B : Finset ℕ) (D : ℕ) : Finset ℤ :=
  (low B D).image (fun b => ((D-b:ℕ):ℤ))

theorem freq_inj (B : Finset ℕ) (D : ℕ) :
    Set.InjOn (fun b : ℕ => ((D-b:ℕ):ℤ)) (↑(low B D)) := by
  intro x hx y hy h
  have := (Finset.mem_filter.1 hx).2
  have := (Finset.mem_filter.1 hy).2
  change ((D-x:ℕ):ℤ)=((D-y:ℕ):ℤ) at h
  omega

theorem half_mask {B : Finset ℕ} {D s : ℕ} (hb : ∀ x ∈ B, x≤2*D)
    (hs : ∀ x ∈ B, 2*D-x ∈ B) (hc : B.card=2*s) :
    (frequencies B D).card=s ∧ (∀ a ∈ frequencies B D, 0<a ∧ a.natAbs≤D) ∧
      mask D (frequencies B D) = poly B := by
  classical
  obtain ⟨he,hcard⟩ := partition hb hs hc
  refine ⟨(Finset.card_image_of_injOn (freq_inj B D)).trans hcard,?_,?_⟩
  · intro a ha
    obtain ⟨b,hm,rfl⟩ := Finset.mem_image.1 ha
    have := (Finset.mem_filter.1 hm).2
    change 0<((D-b:ℕ):ℤ) ∧ D-b≤D
    omega
  · unfold poly
    conv_rhs => rw [he,Finset.sum_union (disjoint B D),high_eq hb hs,Finset.sum_image (reflected_inj B D)]
    rw [mask,frequencies,Finset.sum_image (freq_inj B D),← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    have hl := (Finset.mem_filter.1 hx).2
    change (X:ℤ[X])^(D-(D-x))+X^(D+(D-x))=X^x+X^(2*D-x)
    rw [show D-(D-x)=x by omega,show D+(D-x)=2*D-x by omega]

#print axioms half_mask
end Green82SymmetricFrequencyHalf
