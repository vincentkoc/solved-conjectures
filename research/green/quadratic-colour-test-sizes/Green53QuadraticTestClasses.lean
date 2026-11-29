import Green53CompleteColourTests
import Green53BalancedQuadraticExtremizers

/-! # Colour types that determine whether all common directions vanish -/

open scoped Pointwise

open Green53QuadraticProfiles
open scoped Classical Pointwise
namespace Green53ColourProducts

local notation "F" => ZMod 2
variable {U V I : Type*} [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]

structure ClassModel (U V I : Type*) [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
    extends BalancedModel U V where
  label : V → I
  complete : ∀ Y : Set V, selected_doubles value Y={0} ↔ ∀ i,∃ y∈Y,label y=i
  pairs : ∀ i,∃ a b : V, a≠b ∧ label a=i ∧ label b=i
  rare : ∃ i a b, a≠b ∧ ∀ v,label v=i ↔ v=a ∨ v=b

def sel_class (label : V → I) (p : F × V) : Option I :=
  if p.1=0 then some (label p.2) else none

noncomputable def extend_classes [Fintype U] [Fintype V] [Nontrivial V]
    (E : ClassModel U V I) : ClassModel (F × (V × U)) (F × V) (Option I) where
  toBalancedModel := extend_balanced E.toBalancedModel
  label := sel_class E.label
  pairs := by
    rintro (_|i)
    · obtain ⟨b,ne⟩ := exists_ne (0 : V)
      exact ⟨(1,b),(1,0),fun eq' => ne (congrArg Prod.snd eq'),by simp [sel_class],by simp [sel_class]⟩
    · obtain ⟨a,b,ne,ha,hb⟩ := E.pairs i
      exact ⟨(0,a),(0,b),fun eq' => ne (congrArg Prod.snd eq'),by simp [sel_class,ha],by simp [sel_class,hb]⟩
  rare := by
    obtain ⟨i,a,b,ne,h⟩ := E.rare
    refine ⟨some i,(0,a),(0,b),fun eq' => ne (congrArg Prod.snd eq'),?_⟩
    rintro ⟨c,v⟩
    rcases (show ∀ x : F,x=0 ∨ x=1 from by decide) c with rfl|rfl <;> simp [sel_class,h]
  complete := by
    intro Y
    change selected_doubles (selector_map E.value) Y={0} ↔ _
    rw [selector_test_criterion E.value (uniform_surjective E.value E.balanced),E.complete]
    constructor
    · rintro ⟨old,y,hy⟩ (_|i)
      · exact ⟨(1,y),hy,by simp [sel_class]⟩
      · obtain ⟨v,hv,eq'⟩ := old i
        exact ⟨(0,v),hv,by simp [sel_class,eq']⟩
    · intro covers
      constructor
      · intro i
        obtain ⟨⟨a,v⟩,hv,hi⟩ := covers (some i)
        rcases (show ∀ c : F,c=0 ∨ c=1 from by decide) a with rfl|rfl
        · exact ⟨v,hv,by simpa [sel_class] using hi⟩
        · simp [sel_class] at hi
      · obtain ⟨⟨a,v⟩,hv,hi⟩ := covers none
        rcases (show ∀ c : F,c=0 ∨ c=1 from by decide) a with rfl|rfl
        · simp [sel_class] at hi
        · exact ⟨v,hv⟩

end Green53ColourProducts

#print axioms Green53ColourProducts.ClassModel
#print axioms Green53ColourProducts.sel_class
#print axioms Green53ColourProducts.extend_classes
