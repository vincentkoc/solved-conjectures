import FormalConjectures.Wikipedia.SparseRuler
import Mathlib.Data.Finset.Sym

/-! Reflection overlap bounds for the marks of a complete ruler. -/
namespace SparseRuler.ReflectionBounds

theorem original_type : (type_of% @SparseRuler.wichmann_conjecture) ↔
    ∃ N : ℕ, ∀ g : List ℕ, IsOptimal g → N < g.sum →
      ∃ r s : ℕ, g = wichmannGaps r s ∨ g = (wichmannGaps r s).reverse := Iff.rfl

def core (A : Finset ℕ) (c : ℕ) : Finset ℕ := A.filter fun a => a ≤ c ∧ c-a ∈ A

private theorem reflected {A : Finset ℕ} {c b : ℕ} (hb : b ∈ core A c) :
    c-b ∈ core A c := by
  obtain ⟨ha, hle, hmem⟩ := Finset.mem_filter.mp hb
  exact Finset.mem_filter.mpr ⟨hmem, Nat.sub_le _ _, by simpa [Nat.sub_sub_self hle] using ha⟩

def differences (A : Finset ℕ) : Finset ℤ :=
  (A ×ˢ A).image fun z => (z.1 : ℤ)-z.2

private def pairSum : Sym2 ℕ → ℕ := Sym2.lift ⟨(·+·), Nat.add_comm⟩

theorem difference_count (A : Finset ℕ) (c : ℕ) :
    (differences A).card + (core A c).card^2 ≤
      A.card^2 + ((core A c).card+1).choose 2 := by
  let S := core A c
  let E := (A ×ˢ A) \ (S ×ˢ S)
  let outside := E.image fun z => (z.1 : ℤ)-z.2
  let inside := S.sym2.image fun u => (pairSum u : ℤ)-c
  have sub : differences A ⊆ outside ∪ inside := by
    intro d hd
    obtain ⟨⟨a,b⟩, hm, rfl⟩ := Finset.mem_image.mp hd
    rw [Finset.mem_union]
    by_cases h : (a,b) ∈ S ×ˢ S
    · right
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp h
      refine Finset.mem_image.mpr ⟨Sym2.mk a (c-b), Finset.mk_mem_sym2_iff.mpr ⟨ha,reflected hb⟩, ?_⟩
      change ((a+(c-b) : ℕ) : ℤ)-c = (a : ℤ)-b
      have le := (Finset.mem_filter.mp hb).2.1
      omega
    · left
      exact Finset.mem_image.mpr ⟨(a,b), Finset.mem_sdiff.mpr ⟨hm,h⟩,rfl⟩
  have incl : S ×ˢ S ⊆ A ×ˢ A :=
    Finset.product_subset_product (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have he : E.card+S.card^2=A.card^2 := by
    simpa [E,pow_two] using Finset.card_sdiff_add_card_eq_card incl
  have hi : inside.card ≤ (S.card+1).choose 2 :=
    (Finset.card_image_le).trans_eq (Finset.card_sym2 S)
  have ho : outside.card ≤ E.card := Finset.card_image_le
  have hu := (Finset.card_le_card sub).trans (Finset.card_union_le outside inside)
  change (differences A).card + S.card^2 ≤ A.card^2 + (S.card+1).choose 2
  omega

private theorem zero_mark (g : List ℕ) : 0 ∈ marks g := by
  exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩

theorem complete_interval {g : List ℕ} (h : IsComplete g) :
    Finset.Icc (-(g.sum : ℤ)) (g.sum : ℤ) ⊆ differences (marks g) := by
  intro z hz
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hz
  have hpos (n : ℕ) (hn : n≤g.sum) (hn' : 0<n) :
      ∃ a ∈ marks g, ∃ b ∈ marks g, (a : ℤ)-b=n := by
    obtain ⟨a,ha,b,hb,eq⟩ := Finset.isDifferenceBasis_iff.mp h n (Finset.mem_range.mpr (by omega))
    exact ⟨a,ha,b,hb,by omega⟩
  rcases lt_trichotomy z 0 with neg|rfl|pos
  · obtain ⟨a,ha,b,hb,eq⟩ := hpos (-z).toNat (by omega) (by omega)
    exact Finset.mem_image.mpr ⟨(b,a), Finset.mem_product.mpr ⟨hb,ha⟩,by dsimp; omega⟩
  · exact Finset.mem_image.mpr ⟨(0,0), Finset.mem_product.mpr ⟨zero_mark g,zero_mark g⟩,by simp⟩
  · obtain ⟨a,ha,b,hb,eq⟩ := hpos z.toNat (by omega) (by omega)
    exact Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩,by dsimp; omega⟩

theorem reflection_budget {g : List ℕ} (h : IsComplete g) (c : ℕ) :
    2*g.sum+1+(core (marks g) c).card^2 ≤
      (marks g).card^2 + ((core (marks g) c).card+1).choose 2 := by
  have hl := Finset.card_le_card (complete_interval h)
  rw [Int.card_Icc] at hl
  have hb := difference_count (marks g) c
  omega

#print axioms SparseRuler.ReflectionBounds.original_type
#print axioms SparseRuler.ReflectionBounds.difference_count
#print axioms SparseRuler.ReflectionBounds.complete_interval
#print axioms SparseRuler.ReflectionBounds.reflection_budget
end SparseRuler.ReflectionBounds
