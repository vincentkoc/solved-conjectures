import Green51ShortenedRelations

/-! # Testing affine three-spaces by a finite enumeration of affine relations -/

open Finset Green50Downsets Green50Sharp Green51SimplexSection Green51TenDimensions
open scoped Classical Pointwise
namespace Green51RelationTables
local notation "F" => ZMod 2
variable {G I : Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]
variable {n : ℕ} [Fintype I]

/-- A list of distinct valid words of the correct size enumerates the full relation code. -/
noncomputable def enumerate (a : Fin n → G) (word : I → Cube n)
    (inj : Function.Injective word) (valid : ∀ j, augmented a (word j) = 0)
    (size : Fintype.card I = Fintype.card (augmented a).ker) :
    I ≃ (augmented a).ker :=
  Equiv.ofBijective (fun j => (⟨word j,valid j⟩ : (augmented a).ker))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => inj (congrArg Subtype.val h),size⟩)

omit [Fintype G] [DecidableEq G] in
/-- The relation code of an indexed sixteen-label subset is counted by testing
containment of supports inside the full word table. -/
theorem table_count (a : Fin n → G) (e : I ≃ (augmented a).ker) (s : Finset (Fin n)) :
    Green51ShortenedRelations.contained (augmented a).ker s =
      (univ.filter (fun j : I => supp (e j).val ⊆ s)).card := by
  classical
  have h (z : (augmented a).ker) : (∀ i ∉ s, z.val i = 0) ↔ supp z.val ⊆ s := by
    constructor
    · intro off i hi
      by_contra no
      exact (mem_filter.mp hi).2 (off i no)
    · intro h i no
      by_contra nz
      exact no (h (mem_filter.mpr ⟨mem_univ _,nz⟩))
  let eq := e.subtypeEquiv (p := fun j : I => supp (e j).val ⊆ s)
    (q := fun z : (augmented a).ker => ∀ i ∉ s, z.val i = 0)
    (fun j => (h (e j)).symm)
  rw [Green51ShortenedRelations.contained,←Nat.card_congr eq,Nat.card_eq_fintype_card,Fintype.card_subtype]

theorem affine_iff (a : Fin n → G) (aj : Function.Injective a)
    (large : 5 ≤ n) (free : ¬FlatAt (univ.image a) 0) (e : I ≃ (augmented a).ker) :
    (∃ p,FlatAt (univ.image a) p) ↔
      ∃ j : I,(supp (e j).val).card = 16 ∧
        16 ≤ (univ.filter (fun i : I => supp (e i).val ⊆ supp (e j).val)).card := by
  rw [Green51ShortenedRelations.affine_test a aj large free]
  constructor
  · rintro ⟨x,sz,cnt⟩
    obtain ⟨j,rfl⟩ := e.surjective x
    exact ⟨j,sz,(table_count a e _ ▸ cnt)⟩
  · rintro ⟨j,sz,cnt⟩
    exact ⟨e j,sz,(table_count a e _).symm ▸ cnt⟩

end Green51RelationTables
#print axioms Green51RelationTables.enumerate
#print axioms Green51RelationTables.table_count
#print axioms Green51RelationTables.affine_iff
