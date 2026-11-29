import Green51SparsePairCount

/-! # Preserving affine flats under projection of a binary double -/

open Finset Module
open scoped Classical Pointwise
namespace Green51QuotientLifts
local notation "F" => ZMod 2
variable {G H : Type*} [AddCommGroup G] [Module F G] [DecidableEq G]
  [AddCommGroup H] [Module F H] [DecidableEq H]

theorem binary_pair_bound (A : Finset G) : (A+A).card ≤ A.card.choose 2+1 := by
  let f := fun T : Finset G => ∑ t∈T,t
  let B := (A.powersetCard 2).image f
  have sub : A+A ⊆ insert 0 B := by
    intro z hz
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp hz
    by_cases eq : u=v
    · simp [eq,ZModModule.add_self]
    · exact mem_insert_of_mem (mem_image.mpr ⟨{u,v}, mem_powersetCard.mpr
        ⟨insert_subset hu (singleton_subset_iff.mpr hv),by simp [eq]⟩,by simp [f,eq]⟩)
  calc
    _ ≤ (insert 0 B).card := card_le_card sub
    _ ≤ B.card+1 := card_insert_le ..
    _ ≤ _ := by
      apply Nat.add_le_add_right
      exact (card_image_le (s:=A.powersetCard 2) (f:=f)).trans_eq (card_powersetCard ..)

/-- The projection is injective on the entire double if the projected family
already realizes every possible unordered distinct sum. -/
theorem faithful_double (B : Finset G) (P : G →ₗ[F] H)
    (size : (B.image P).card = B.card)
    (allpairs : (B.image P+B.image P).card = (B.image P).card.choose 2+1) :
    Set.InjOn P (↑(B+B):Set G) := by
  apply card_image_iff.mp
  rw [image_add,allpairs,size]
  exact le_antisymm (by
    have small := card_image_le (s:=B+B) (f:=P)
    rwa [image_add,allpairs,size] at small) (binary_pair_bound B)

omit [DecidableEq G] in
/-- A map injective on a family takes each of its affine flats to an affine
flat of the same dimension. -/
theorem project_flat (D : Finset G) (P : G →ₗ[F] H) (faith : Set.InjOn P (D:Set G))
    (W : Submodule F G) (x : G) (inside : x +ᵥ (W:Set G) ⊆ D) :
    finrank F (W.map P) = finrank F W ∧ P x +ᵥ (W.map P:Set H) ⊆ D.image P := by
  have inj : Function.Injective (P.comp W.subtype) := by
    intro u v eq
    have hit (w : W) : x+w.val ∈ D := inside ⟨w.val,w.property,rfl⟩
    apply Subtype.ext
    apply add_left_cancel (a:=x)
    apply faith (hit u) (hit v)
    change P (u:G)=P (v:G) at eq
    simpa only [map_add] using congrArg (P x+·) eq
  refine ⟨?_,?_⟩
  · have rr : (P.comp W.subtype).range = W.map P := by
      ext z; constructor
      · rintro ⟨w,rfl⟩; exact ⟨w.val,w.property,rfl⟩
      · rintro ⟨w,hw,rfl⟩; exact ⟨⟨w,hw⟩,rfl⟩
    rw [←rr]
    exact (P.comp W.subtype).finrank_range_of_inj inj
  · rintro _ ⟨v,⟨w,hw,rfl⟩,rfl⟩
    exact mem_image.mpr ⟨x+w,inside ⟨w,hw,rfl⟩,P.map_add x w⟩

/-- Four labels give at most seven sums, too few for an affine three-flat. -/
theorem few_avoid (B : Finset G) (small : B.card≤4) (W : Submodule F G) (x : G)
    (inside : x +ᵥ (W:Set G) ⊆ ↑(B+B)) : finrank F W≤2 := by
  let f (w : W) : ↥(B+B) := ⟨x+w.val,inside ⟨w.val,w.property,rfl⟩⟩
  have inj : Function.Injective f := fun _ _ eq => Subtype.ext (add_left_cancel (congrArg Subtype.val eq))
  letI : Finite W := Finite.of_injective f inj
  letI : Fintype W := Fintype.ofFinite W
  have count := Fintype.card_le_of_injective f inj
  rw [Module.card_eq_pow_finrank (K:=F),ZMod.card,Fintype.card_coe] at count
  have h := binary_pair_bound B
  have bound := Nat.choose_le_choose 2 small
  have six : Nat.choose 4 2=6 := by decide
  by_contra! high
  have lower := Nat.pow_le_pow_right (n:=2) (by decide) high
  norm_num at lower
  omega

theorem lifts_avoid (B : Finset G) (P : G →ₗ[F] H)
    (size : (B.image P).card=B.card)
    (avoid : ∀ (V : Submodule F H) (x : H), x +ᵥ (V:Set H) ⊆ ↑(B.image P+B.image P) →
      finrank F V≤2) :
    ∀ (W : Submodule F G) (x : G), x +ᵥ (W:Set G) ⊆ ↑(B+B) → finrank F W≤2 := by
  by_cases small : B.card≤4
  · exact few_avoid B small
  have large : 5≤B.card := by omega
  have no : ¬∃ V : Submodule F H, finrank F V=3 ∧ ∀ w∈V,w∈B.image P+B.image P := by
    rintro ⟨V,rank,inside⟩
    have h := avoid V 0 (by simpa only [zero_vadd] using
      (show (V:Set H) ⊆ ↑(B.image P+B.image P) from fun w hw => inside w hw))
    exact (by decide : ¬3≤2) (rank ▸ h)
  have count := Green51QuotientExamples.count_double (B.image P) (size.symm ▸ large) no
  intro W x inside
  obtain ⟨rank,sub⟩ := project_flat _ P (faithful_double _ _ size count) W x inside
  rw [image_add] at sub
  exact rank ▸ avoid (W.map P) (P x) sub

end Green51QuotientLifts

#print axioms Green51QuotientLifts.binary_pair_bound
#print axioms Green51QuotientLifts.faithful_double
#print axioms Green51QuotientLifts.project_flat
#print axioms Green51QuotientLifts.few_avoid
#print axioms Green51QuotientLifts.lifts_avoid
