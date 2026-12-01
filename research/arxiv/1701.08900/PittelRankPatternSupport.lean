import PittelStableRankSlots

/-! Counts are invariant under relabelling the workers present in the first n ranks. -/

set_option pp.fullNames true
open Finset

namespace Arxiv.«1701.08900».RankPatterns

abbrev Rows (n : ℕ) (W : Type*) := Fin n → Fin n ↪ W

def includeRows {n : ℕ} {W V : Type*} (e : W ↪ V) (r : Rows n W) : Rows n V :=
  fun i => (r i).trans e

theorem valid_include {n : ℕ} {W V : Type*} (e : W ↪ V) (r : Rows n W)
    (worker : V → Equiv.Perm (Fin n)) (s : Fin n → Fin n) :
    Valid (includeRows e r) worker s ↔ Valid r (worker ∘ e) s := by
  change (Function.Injective (fun i => e (r i (s i))) ∧ _) ↔ _
  have hi : Function.Injective (fun i => e (r i (s i))) ↔ Function.Injective (fun i => r i (s i)) :=
    ⟨fun h _ _ he => h (congrArg e he), fun h => e.injective.comp h⟩
  simp only [Valid,includeRows,Function.Embedding.trans_apply,Function.comp_apply,
    e.injective.eq_iff,hi]

theorem count_include {n : ℕ} {W V : Type*} (e : W ↪ V) (r : Rows n W)
    (worker : V → Equiv.Perm (Fin n)) :
    slotCount (includeRows e r) worker = slotCount r (worker ∘ e) := by
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun s => valid_include e r worker s))

noncomputable def support {n : ℕ} {W : Type*} (r : Rows n W) : Finset W := by
  classical
  exact univ.image (fun z : Fin n × Fin n => r z.1 z.2)

theorem mem_support {n : ℕ} {W : Type*} (r : Rows n W) (w : W) :
    w ∈ support r ↔ ∃ i j, r i j = w := by
  classical
  simp [support]

def Covers {n : ℕ} {W : Type*} (r : Rows n W) := ∀ w, ∃ i j, r i j = w

noncomputable def restrictRows {n : ℕ} {W : Type*} (r : Rows n W) : Rows n (support r) :=
  fun i => ⟨fun j => ⟨r i j,(mem_support r _).2 ⟨i,j,rfl⟩⟩,
    fun _ _ h => (r i).injective (congrArg Subtype.val h)⟩

theorem restrict_covers {n : ℕ} {W : Type*} (r : Rows n W) : Covers (restrictRows r) := by
  rintro ⟨w,hw⟩
  obtain ⟨i,j,he⟩ := (mem_support r _).1 hw
  exact ⟨i,j,Subtype.ext he⟩

theorem include_restrict {n : ℕ} {W : Type*} (r : Rows n W) :
    includeRows (Function.Embedding.subtype (· ∈ support r)) (restrictRows r)=r := by
  funext i
  exact Function.Embedding.ext (fun _ => rfl)

theorem support_card_le {n : ℕ} {W : Type*} (r : Rows n W) : (support r).card ≤ n^2 := by
  classical
  simpa [support,pow_two] using
    (card_image_le (s:=univ) (f:=fun z : Fin n × Fin n => r z.1 z.2))

#print axioms Arxiv.«1701.08900».RankPatterns.count_include
#print axioms Arxiv.«1701.08900».RankPatterns.support_card_le

end Arxiv.«1701.08900».RankPatterns
