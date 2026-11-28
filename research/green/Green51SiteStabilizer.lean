import Green51FrameFibre

/-! # Permutations of the sites induced by affine coordinate changes -/
open Green50Downsets Green51FrameMass Green51FrameGrowth
namespace Green51SiteStabilizer
local notation "F" => ZMod 2
local notation "V" => Cube 12

def group {n : ℕ} (s : Fin n → V) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {σ | ∃ (g : V ≃ₗ[F] V) (t : V), ∀ i, s (σ i) = g (s i)+t}
  one_mem' := ⟨LinearEquiv.refl F V,0,by simp⟩
  mul_mem' := by
    rintro σ τ ⟨g,u,hg⟩ ⟨h,v,hh⟩
    exact ⟨h.trans g,g v+u,fun i => by
      change s (σ (τ i)) = _
      rw [hg,hh]
      simp [add_assoc]⟩
  inv_mem' := by
    rintro σ ⟨g,t,h⟩
    refine ⟨g.symm,-g.symm t,fun i => ?_⟩
    have hi := h (σ.symm i)
    rw [Equiv.apply_symm_apply] at hi
    rw [hi]
    simp [add_assoc]

theorem change_unique {n : ℕ} (s : Fin n → V)
    (contains : ∀ j,∃ i,s i=vertex j) {g h : Change}
    (agree : ∀ i,applyChange g (s i)=applyChange h (s i)) : g=h := by
  apply determined
  intro j
  obtain ⟨i,hi⟩ := contains j
  simpa only [hi] using agree i
/-- For a set spanning the reference frame, its site permutations count each
affine symmetry exactly once. -/
theorem group_card {n : ℕ} (s : Fin n → V) (inj : Function.Injective s)
    (contains : ∀ j,∃ i,s i=vertex j) :
    Nat.card (group s) = Nat.card {a : Change //
      (Finset.univ.image s).image (applyChange a)=Finset.univ.image s} := by
  classical
  let A := Finset.univ.image s
  have exists_change (σ : group s) : ∃ g : Change,∀ i,s (σ.val i)=applyChange g (s i) := by
    obtain ⟨l,t,h⟩ := σ.property
    exact ⟨(l,t),h⟩
  choose motion moves using exists_change
  have memA {x} : x∈A ↔ ∃ i,s i=x := by simp [A]
  have onto (σ : group s) : A.image (applyChange (motion σ))=A := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨i,rfl⟩ := memA.mp hx
      exact memA.mpr ⟨σ.val i,moves σ i⟩
    · intro hy
      obtain ⟨i,rfl⟩ := memA.mp hy
      exact Finset.mem_image.mpr ⟨s (σ.val.symm i),memA.mpr ⟨_,rfl⟩,by
        simpa using (moves σ (σ.val.symm i)).symm⟩
  let f (σ : group s) : {a : Change // A.image (applyChange a)=A} :=
    ⟨motion σ,onto σ⟩
  apply Nat.card_congr (Equiv.ofBijective f _)
  constructor
  · intro σ τ h
    have eq : motion σ=motion τ := congrArg Subtype.val h
    apply Subtype.ext
    apply Equiv.ext
    intro i
    exact inj ((moves σ i).trans ((congrArg (fun a => applyChange a (s i)) eq).trans (moves τ i).symm))
  · intro a
    have each (i) : ∃ j,s j=applyChange a.val (s i) := by
      apply memA.mp
      exact a.property.le (Finset.mem_image_of_mem _ (memA.mpr ⟨i,rfl⟩))
    choose m hm using each
    have mi : Function.Injective m := by
      intro i j eq
      have h := (hm i).symm.trans ((congrArg s eq).trans (hm j))
      exact inj (a.val.1.injective (add_right_cancel h))
    let σ := Equiv.ofBijective m ⟨mi,Finite.surjective_of_injective mi⟩
    let g : group s := ⟨σ,a.val.1,a.val.2,hm⟩
    refine ⟨g,Subtype.ext (change_unique s contains ?_)⟩
    intro i
    exact (moves g i).symm.trans (hm i)

end Green51SiteStabilizer
#print axioms Green51SiteStabilizer.group
#print axioms Green51SiteStabilizer.change_unique

#print axioms Green51SiteStabilizer.group_card
