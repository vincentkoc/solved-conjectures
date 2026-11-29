import Green51MaximumRoot

/-! # The deficit outside a witness for each vertical sum -/

namespace Green51FibreGraphs
open Finset Green51FibreDefect
open scoped Pointwise Classical
variable {G W : Type*} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G] [DecidableEq G]
  [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] [DecidableEq W]

theorem exceptional_rows {R T : Finset G} {C : Finset (Finset G)} (zero : 0 ∈ R)
    (cap : ∀ B, Good R B → B.card ≤ T.card)
    (minimal : ∀ B, Cover R B → cost T.card C ≤ cost T.card B)
    {A : Finset (W × G)} (rep : Exact R A) :
    ∃ J : Finset W, J.card ≤ R.card ∧
      A.card + cost T.card C + ∑ w ∈ Jᶜ, (T.card - (rows A w).card) ≤ Fintype.card W * T.card := by
  classical
  have safe (w : W) : rows A w + rows A w ⊆ R := by
    intro x hx
    exact ((rep 0 x).mp ((vertical _ _).mpr ⟨w, hx⟩)).resolve_left (not_not.mpr rfl)
  choose S good large includes using (fun w : W => normalize zero (safe w))
  have hits (x : R) : ∃ w, x.val ∈ S w + S w := by
    obtain ⟨w, mem⟩ := (vertical A x).mp ((rep 0 x).mpr (Or.inr x.property))
    exact ⟨w, includes w mem⟩
  choose pick hpick using hits
  let J := univ.image pick
  have jsize : J.card ≤ R.card := by simpa [J] using
    (card_image_le (s := (univ : Finset R)) (f := pick))
  have cov : Cover R (J.image S) := by
    refine ⟨?_, fun v hv => ?_⟩
    · intro B mem
      obtain ⟨w, _, rfl⟩ := mem_image.mp mem
      exact good w
    · let x : R := ⟨v,hv⟩
      exact ⟨S (pick x), mem_image_of_mem S (mem_image_of_mem pick (mem_univ x)), hpick x⟩
  have cost_le : cost T.card C ≤ ∑ w ∈ J, (T.card - (rows A w).card) := by
    calc
      _ ≤ cost T.card (J.image S) := minimal _ cov
      _ ≤ ∑ w ∈ J, (T.card - (S w).card) := sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
      _ ≤ _ := sum_le_sum fun w _ => Nat.sub_le_sub_left (large w) _
  have count : A.card = ∑ w, (rows A w).card := by
    simpa only [pack_rows] using pack_card (rows A)
  have total : A.card + ∑ w, (T.card - (rows A w).card) = Fintype.card W * T.card := by
    rw [count, ← sum_add_distrib]
    simp [Nat.add_sub_of_le ((large _).trans (cap _ (good _))), Nat.mul_comm]
  refine ⟨J, jsize, ?_⟩
  have parts := sum_add_sum_compl J (fun w => T.card - (rows A w).card)
  omega
end Green51FibreGraphs

#print axioms Green51FibreGraphs.exceptional_rows
