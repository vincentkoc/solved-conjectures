import Erdos478CommonRootPower
import Erdos478SpacingCertificate

/-! # How many starting positions contribute to one translated resultant -/
namespace Erdos478.PrimeSpacing
open Finset Polynomial LocalSpacing RootValuation
open scoped Classical
noncomputable section

/-- All distinct collision pairs with one fixed pair of lengths and offset. -/
def signatureStarts (p k l t : ℕ) : Finset ℕ := (range p).filter fun i =>
  Collision p i k ∧ Collision p (i+t) l ∧ (i,k)≠(i+t,l)

theorem signature_power {p k l : ℕ} (hp : p.Prime) (hk : 0<k) (hl : 0<l) (t : ℕ) :
    p^(signatureStarts p k l t).card ∣ factor k l t := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let S := signatureStarts p k l t
  by_cases bad : (k,k)=(t+l,l)
  · have zero : S=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨_,_,ne⟩ := (mem_filter.mp hi).2
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj bad
      exact ne (Prod.ext (by omega) h₂)
    change p^S.card ∣ _
    simp [zero]
  let C := S.image (fun i : ℕ => (i:ZMod p))
  have sz : C.card=S.card := by
    apply card_image_of_injOn
    intro i hi j hj eq
    have li := mem_range.mp (mem_filter.mp hi).1
    have lj := mem_range.mp (mem_filter.mp hj).1
    have e := congrArg ZMod.val eq
    simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt li,Nat.mod_eq_of_lt lj] using e
  let f := translatedGap ℤ k k
  let g := translatedGap ℤ (t+l) l
  have roots (x : ZMod p) (hx : x∈C) :
      (f.map (Int.castRingHom (ZMod p))).IsRoot x ∧ (g.map (Int.castRingHom (ZMod p))).IsRoot x := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨⟨_,_,top,eq⟩,⟨_,_,top',eq'⟩,_⟩ := (mem_filter.mp hi).2
    have first := collision_root (a:=i) hp (le_refl i) (by omega : i< i+k) top eq
    have second := collision_root (a:=i) hp (by omega : i ≤ i+t) (by omega : i+t< i+t+l) top' eq'
    simp only [Nat.add_sub_cancel_left] at first second
    dsimp only [f,g]
    rw [map_translated,map_translated]
    exact ⟨first,by simpa only [Nat.add_assoc,Nat.add_sub_cancel_left] using second⟩
  have df := translated_degree ℤ k hk
  have dg := translated_degree ℤ (t+l) hl
  have pow := common_root_finset f g df.monic C (fun x hx => (roots x hx).1) (fun x hx => (roots x hx).2)
  change p^S.card ∣ _
  rw [factor,if_neg bad,←sz]
  simpa only [f,g,df.natDegree_eq,dg.natDegree_eq,gapResultant] using pow

#print axioms signatureStarts
#print axioms signature_power
end
end Erdos478.PrimeSpacing
