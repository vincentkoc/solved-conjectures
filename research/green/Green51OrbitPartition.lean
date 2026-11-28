import Mathlib.SetTheory.Cardinal.Finite

/-! # Counting the labelled members of a finite partition -/
namespace Green51OrbitPartition

theorem mass {X I : Type*} [Finite X] [Fintype I] (good : X → Prop)
    (orbit : I → X → Prop) (member : ∀ i x,orbit i x → good x)
    (one : ∀ x,good x → ∃! i,orbit i x) :
    Nat.card {x // good x} = ∑ i, Nat.card {x // orbit i x} := by
  classical
  let f (a : Σ i, {x // orbit i x}) : {x // good x} := ⟨a.2.val,member a.1 a.2.val a.2.property⟩
  have inj : Function.Injective f := by
    rintro ⟨i,a,ha⟩ ⟨j,b,hb⟩ same
    have e : a=b := congrArg Subtype.val same
    subst b
    obtain ⟨k,_,uniq⟩ := one a (member i a ha)
    have h := (uniq i ha).trans (uniq j hb).symm
    subst j
    rfl
  have onto : Function.Surjective f := by
    rintro ⟨x,hx⟩
    obtain ⟨k,h,_⟩ := one x hx
    exact ⟨⟨k,x,h⟩,rfl⟩
  rw [←Nat.card_congr (Equiv.ofBijective f ⟨inj,onto⟩),Nat.card_sigma]
end Green51OrbitPartition
#print axioms Green51OrbitPartition.mass
