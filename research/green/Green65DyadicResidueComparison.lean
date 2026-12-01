import Green65DyadicFreedom
import FormalConjectures.GreensOpenProblems.«65»

/-! The least representatives give both the intrinsic modular extremum
and square-difference-free sets in the integer interval of the pinned problem. -/

open Finset Green65DyadicFreedom
open scoped Pointwise

namespace Green65DyadicResidueComparison

def ResidueFree {m : ℕ} (S : Finset (ZMod m)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ z : ZMod m, y + z^2 ≠ x

theorem residue_iff (n : ℕ) (S : Finset (ZMod (2^n))) :
    ResidueFree S ↔ Free n (S.image ZMod.val) := by
  constructor
  · intro h a ha b hb ab hit
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    obtain ⟨t,ht⟩ := hit
    exact h x hx y hy (fun eq => ab (congrArg ZMod.val eq)) t (by simpa only [ZMod.natCast_zmod_val] using ht)
  · intro h x hx y hy xy t ht
    apply h _ (mem_image_of_mem ZMod.val hx) _ (mem_image_of_mem ZMod.val hy)
      (fun eq => xy (ZMod.val_injective _ eq))
    exact ⟨t,by simpa only [ZMod.natCast_zmod_val] using ht⟩

theorem residue_extremum {n c : ℕ} (ex : Extremal n c) :
    (∀ S : Finset (ZMod (2^n)), ResidueFree S → S.card ≤ c) ∧
    ∃ S : Finset (ZMod (2^n)), ResidueFree S ∧ S.card=c := by
  constructor
  · intro S hf
    rw [← card_image_of_injective S (ZMod.val_injective (2^n))]
    apply ex.upper _ _ ((residue_iff n S).1 hf)
    intro a ha
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    exact mem_range.mpr x.val_lt
  · obtain ⟨A,bd,hf,hc⟩ := ex.attained
    let S := A.image (fun x : ℕ => (x : ZMod (2^n)))
    have back : S.image ZMod.val = A := by
      ext a
      constructor
      · rintro h
        obtain ⟨v,hv,rfl⟩ := mem_image.mp h
        obtain ⟨x,hx,rfl⟩ := mem_image.mp (show v ∈ A.image (fun u : ℕ => (u : ZMod (2^n))) from hv)
        rw [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp (bd hx))]
        exact hx
      · intro ha
        have hv := mem_image_of_mem ZMod.val (mem_image_of_mem (fun x : ℕ => (x : ZMod (2^n))) ha)
        simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp (bd ha))] using hv
    refine ⟨S,(residue_iff n S).2 (back ▸ hf),?_⟩
    rw [← card_image_of_injective S (ZMod.val_injective (2^n)),back,hc]

theorem integer_witness {n c : ℕ} (ex : Extremal n c) :
    ∃ B : Finset ℤ, B ⊆ Icc 1 (2^n : ℤ) ∧ B.card = c ∧
      ∀ d ∈ B-B, ¬ Green65.IsNonzeroSquare d := by
  obtain ⟨A,bd,hf,hc⟩ := ex.attained
  let f := fun x : ℕ => (x:ℤ)+1
  refine ⟨A.image f,?_,?_,?_⟩
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    have h := mem_range.mp (bd ha)
    have hz : (a:ℤ) < 2^n := by exact_mod_cast h
    exact mem_Icc.mpr (by dsimp [f]; omega)
  · rw [card_image_of_injective _ (show Function.Injective f by intro a b h; dsimp [f] at h; omega),hc]
  · intro d hd sq
    obtain ⟨_,hx,_,hy,rfl⟩ := mem_sub.mp hd
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    obtain ⟨t,ht,hab⟩ := sq
    change (a:ℤ)+1-((b:ℤ)+1)=(t:ℤ)^2 at hab
    have pos : 0 < (t:ℤ)^2 := by positivity
    apply hf a ha b hb (by intro eq; subst b; omega)
    apply (hit_iff_dvd ..).2
    exact ⟨t,by rw [show (a:ℤ)-b-(t:ℤ)^2=0 by omega]; exact dvd_zero _⟩

end Green65DyadicResidueComparison
