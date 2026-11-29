import Green51FibreCoverPlacement
import Green51FibreTranslations
import Green51SumsetFibres

/-! # The exact maximum size from a minimum cover cost -/

namespace Green51FibreGraphs
open Finset Green51FibreDefect
open scoped Pointwise Classical
variable {W G : Type*} [AddCommGroup W] [Module (ZMod 2) W] [AddCommGroup G] [Module (ZMod 2) G]
variable [Fintype W] [DecidableEq W] [Fintype G] [DecidableEq G]
def Exact (R : Finset G) (A : Finset (W×G)) : Prop :=
  ∀ w v, (w, v) ∈ A+A ↔ w ≠ 0 ∨ v ∈ R

theorem size_upper {R T : Finset G} {C : Finset (Finset G)} (zero : 0 ∈ R)
    (cap : ∀ B, Good R B → B.card ≤ T.card)
    (minimal : ∀ B, Cover R B → cost T.card C ≤ cost T.card B)
    {A : Finset (W×G)} (rep : Exact R A) : A.card+cost T.card C ≤ Fintype.card W*T.card := by
  classical
  have safe (w : W) : rows A w+rows A w ⊆ R := by
    intro x hx
    exact ((rep 0 x).mp ((vertical _ _).mpr ⟨w, hx⟩)).resolve_left (not_not.mpr rfl)
  choose S good large includes using (fun w : W => normalize zero (safe w))
  have hits (x : G) (hx : x ∈ R) : ∃ w, x ∈ S w+S w := by
    obtain ⟨w, mem⟩ := (vertical A x).mp ((rep _ _).mpr (Or.inr hx))
    exact ⟨w, includes w mem⟩
  have count : A.card = ∑ w, (rows A w).card := by
    simpa only [pack_rows] using pack_card (rows A)
  rw [count]
  exact (Nat.add_le_add_right (sum_le_sum fun w _ => large w) _).trans (optimal_upper minimal good hits cap)

theorem size_attained {R T : Finset G} {C : Finset (Finset G)} {f : W → G} (complete : Complete f)
    (safe : Good R T) (cap : ∀ B, Good R B → B.card ≤ T.card) (cov : Cover R C)
    (fits : C.card ≤ Fintype.card W) :
    ∃ A : Finset (W×G), Exact R A ∧ A.card+cost T.card C = Fintype.card W*T.card := by
  classical
  obtain ⟨S, good, hit, eq⟩ := place_cover cov safe fits cap
  refine ⟨pack (shifted f S), fun w v => ?_, ?_⟩
  · exact (lift_exact complete S (fun i => (good i).1) w v).trans
      (or_congr_right ⟨fun ⟨z, h⟩ => (good z).2 h, hit v⟩)
  · rw [pack_card]
    simpa only [shifted, card_image_of_injective _ (add_right_injective _)] using eq

theorem maximum_size {R : Finset G} (zero : 0 ∈ R) :
    ∃ T C, Good R T ∧ (∀ B, Good R B → B.card ≤ T.card) ∧ Cover R C ∧ C.card ≤ R.card ∧
      (∀ B, Cover R B → cost T.card C ≤ cost T.card B) ∧
      ∀ (W : Type) [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] [DecidableEq W]
        (f : W → G), Complete f → R.card ≤ Fintype.card W →
        ∃ A : Finset (W×G), Exact R A ∧ A.card+cost T.card C = Fintype.card W*T.card ∧
        ∀ U : Finset (W×G), Exact R U → U.card ≤ A.card := by
  classical
  obtain ⟨T, ht, cap⟩ := optimal_seed zero
  obtain ⟨C, cov, few, minimal⟩ := cheapest zero T.card
  refine ⟨T, C, ht, cap, cov, few, minimal, ?_⟩
  intro W _ _ _ _ f complete fits
  obtain ⟨A, hA, eq⟩ := size_attained complete ht cap cov (few.trans fits)
  exact ⟨A, hA, eq, fun U hu => by have h := size_upper zero cap minimal hu; omega⟩
end Green51FibreGraphs

#print axioms Green51FibreGraphs.Exact
#print axioms Green51FibreGraphs.size_upper
#print axioms Green51FibreGraphs.size_attained
#print axioms Green51FibreGraphs.maximum_size
