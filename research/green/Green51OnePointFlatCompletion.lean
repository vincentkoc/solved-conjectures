import Green51DeletionBudget

/-! # One-point completion of a punctured affine flat -/

open Finset Green51TenDimensions
open scoped Classical Pointwise
namespace Green51FlatDeletions
local notation "F" => ZMod 2
variable {G : Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]

def near (C : Finset G) (r : ℕ) (z : G) : Prop :=
  z∉C+C ∧ ∃W : Submodule F G, Module.finrank F W=r ∧ ∀w : W,w≠0 → z+w.val∈C+C

def hasFlat (C : Finset G) (r : ℕ) : Prop :=
  ∃ (p : G) (W : Submodule F G), Module.finrank F W=r ∧ p +ᵥ (W : Set G) ⊆ ↑(C+C)

/-- When the enlarged double has no linear three-space, one new pair sum completes each newly covered flat. -/
theorem one_insertion {A : Finset G} (old : A.Nonempty) {x : G}
    (noLinear : ¬FlatAt (insert x A) 0) {r : ℕ} (high : 3≤r) (safe : ¬hasFlat A r) :
    hasFlat (insert x A) r ↔ ∃y∈A,near A r (x+y) := by
  classical
  have sub : A⊆insert x A := subset_insert _ _
  constructor
  · rintro ⟨p,W,k,covers⟩
    let M := missing A W p
    have non : M.Nonempty := by
      by_contra! empty
      refine safe ⟨p,W,k,?_⟩
      rintro z ⟨w,hw,rfl⟩
      change p+w∈A+A
      by_contra absent
      exact (notMem_empty (⟨w,hw⟩ : W)) (empty ▸ (mem_filter.mpr ⟨mem_univ _,absent⟩ : (⟨w,hw⟩ : W)∈M))
    obtain ⟨w,hw⟩ := non
    have few : M.card≤1 := by
      apply (deletion_bound sub noLinear W p covers (k ▸ high)).trans
      have only : (insert x A)\A⊆{x} := by
        intro z hz
        exact mem_singleton.mpr ((mem_insert.mp (mem_sdiff.mp hz).1).resolve_right (mem_sdiff.mp hz).2)
      simpa using card_le_card only
    have miss : p+w.val∉A+A := (mem_filter.mp hw).2
    have n : near A r (p+w.val) := by
      refine ⟨miss,W,k,?_⟩
      intro u hu
      by_contra absent
      have other : w+u∈M := mem_filter.mpr ⟨mem_univ _,by simpa [add_assoc] using absent⟩
      have same := card_le_one.mp few w hw (w+u) other
      exact hu (add_left_cancel ((add_zero w).trans same).symm)
    obtain ⟨a,ha,b,hb,eq⟩ := mem_add.mp (covers ⟨w.val,w.property,rfl⟩)
    change a+b=p+w.val at eq
    have z : (0:G)∈A+A := by obtain ⟨u,hu⟩ := old; simpa [ZModModule.add_self] using add_mem_add hu hu
    rcases mem_insert.mp ha with h|h <;> rcases mem_insert.mp hb with j|j
    · subst a;subst b;rw [ZModModule.add_self] at eq;exact False.elim (miss (eq ▸ z))
    · exact ⟨b,j,by simpa only [←eq,h] using n⟩
    · exact ⟨a,h,by simpa only [←eq,j,add_comm a x] using n⟩
    · exact False.elim (miss (eq ▸ add_mem_add h j))
  · rintro ⟨y,hy,_,W,k,rest⟩
    refine ⟨x+y,W,k,?_⟩
    rintro z ⟨w,hw,rfl⟩
    change x+y+w∈insert x A+insert x A
    by_cases zero : (⟨w,hw⟩ : W)=0
    · have h : w=0 := congrArg Subtype.val zero
      rw [h,add_zero];exact add_mem_add (mem_insert_self _ _) (sub hy)
    · exact add_subset_add sub sub (rest ⟨w,hw⟩ zero)

end Green51FlatDeletions
#print axioms Green51FlatDeletions.one_insertion
