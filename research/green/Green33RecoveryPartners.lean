import Green33RecoveryCells
import Green33FixedKernelTrimming
/-! Bounds on repeated quotient labels and on partner coincidences. -/
open Finset Green33KernelLaw Green33TailEnergy Green33TranslateOverlap
open scoped BigOperators
namespace Green33LiftRecovery
variable {C H : Type*} [AddCommGroup C] [DecidableEq C]
  [Fintype H] [AddCommGroup H] [DecidableEq H]

def active (π : H →+ C) (T : Finset H) : Finset T :=
  univ.filter fun a => a.val∈singleCore π T

theorem active_inj (π : H →+ C) (T : Finset H) :
    Set.InjOn (π ∘ (Subtype.val : T → H)) (active π T) := by
  intro a ha b hb eq
  exact Subtype.ext (core_inj π T (mem_filter.mp ha).2 (mem_filter.mp hb).2 eq)

theorem inactive_card (π : H →+ C) (T : Finset H) : (active π T)ᶜ.card=(T\singleCore π T).card := by
  have eq : (active π T)ᶜ.image (Subtype.val : T → H)=T\singleCore π T := by
    ext x
    constructor
    · intro hx
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      exact mem_sdiff.mpr ⟨a.property,fun mem => (mem_compl.mp ha) (mem_filter.mpr ⟨mem_univ _,mem⟩)⟩
    · intro hx
      obtain ⟨mem,no⟩ := mem_sdiff.mp hx
      exact mem_image.mpr ⟨⟨x,mem⟩,mem_compl.mpr (fun h => no (mem_filter.mp h).2),rfl⟩
  rw [←eq,card_image_of_injective _ Subtype.val_injective]

theorem partner_cap (π : H →+ C) (onto : Function.Surjective π) (T : Finset H) (B : Finset T)
    (v : C) (ne : v≠0) : (partners B (π ∘ (Subtype.val : T → H)) v).card ≤
      Fintype.card π.ker * maxDifference T := by
  classical
  let X (d : H) := (T ×ˢ T).filter fun p => p.1-p.2=d
  let F := fibre π v
  have sub : (partners B (π ∘ (Subtype.val : T → H)) v).image Subtype.val ⊆ (F.biUnion X).image Prod.snd := by
    intro s hs
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hs
    obtain ⟨b,hb,eq⟩ := mem_image.mp (mem_filter.mp ha).2
    change π b.val=π a.val+v at eq
    apply mem_image.mpr
    refine ⟨(b.val,a.val),mem_biUnion.mpr ⟨b.val-a.val,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩,rfl⟩
    · rw [map_sub,eq]; abel
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨b.property,a.property⟩,rfl⟩
  rw [←card_image_of_injective _ (Subtype.val_injective (p:=fun h => h∈T))]
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ _ := card_image_le
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _ ∈ F,maxDifference T := by
      apply sum_le_sum
      intro d hd
      apply le_sup (f:=fun d => diffReps T d)
      refine mem_erase.mpr ⟨?_,mem_univ _⟩
      rintro rfl
      exact ne ((mem_filter.mp hd).2.symm.trans (map_zero _))
    _ = _ := by simp [F,fibre_size π onto]
#print axioms partner_cap
#print axioms inactive_card
end Green33LiftRecovery
