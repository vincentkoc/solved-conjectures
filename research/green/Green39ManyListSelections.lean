import Green39ArbitraryTestGrid
import Green39ShortSelections

/-! # One final list of centres hitting all the selected Cartesian images -/

open Finset Green39FiniteTestLists Green39ArbitraryTestGrid Green39ShortSelections
open scoped Classical Pointwise

namespace Green39ManyListSelections

universe u
variable {G Z I : Type u} [DecidableEq G] [DecidableEq Z]

theorem hit (Ss : List (Finset G)) (J : Finset I) (T : Finset Z) (f : I → List G → Z)
    {s H k N M h B r v : ℕ} (sp : 0 < s) (kp : 0 < k) (fit : s ≤ k) (level : H ≤ s) (np : 0 < N)
    (dims : Ss.length ≤ h) (sizes : ∀ S∈Ss,k ≤ S.card ∧ S.card ≤ N)
    (indexCost : J.card*T.card*N^Ss.length ≤ B) (sparse : ∀ i∈J,fibres T M Ss (f i))
    (thinCost : (B:ℝ)*(s^(h-1)*M).choose H*((s:ℝ)/k)^H<1)
    (inside : ∀ i∈J,∀ l∈Green39FiniteTestLists.box Ss,f i l∈T)
    (rich : r*H^Ss.length < s^Ss.length) (hitCost : J.card*(T.card-r)^v < T.card^v) :
    ∃ Us,chosen s Us Ss ∧ ∃ W ⊆ T,W.card ≤ v ∧ ∀ i∈J,∃ l∈Green39FiniteTestLists.box Us,f i l∈W := by
  classical
  obtain ⟨Us,sel,bound⟩ := select_grid Ss J T f sp kp fit level np dims sizes indexCost sparse thinCost
  let L := fun i => (Green39FiniteTestLists.box Us).image (f i)
  have sub (i : I) (hi : i∈J) : L i ⊆ T := by
    intro z hz
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hz
    exact inside i hi l (chosen_subset sel hl)
  have many (i : I) (hi : i∈J) : r ≤ (L i).card := by
    have ct := card_le_mul_card_image_of_maps_to (s:=Green39FiniteTestLists.box Us) (t:=L i) (f:=f i)
      (fun l hl => mem_image_of_mem _ hl) (H^Ss.length) (fun z hz => bound i hi z (sub i hi hz))
    rw [chosen_size sel,Nat.mul_comm (H^Ss.length)] at ct
    by_contra! small
    exact (not_lt_of_ge ct) ((Nat.mul_le_mul_right _ small.le).trans_lt rich)
  have cost : ∑ i∈J,(T\L i).card^v < T.card^v := by
    apply lt_of_le_of_lt (sum_le_sum fun i hi => Nat.pow_le_pow_left
      (show (T\L i).card ≤ T.card-r by rw [card_sdiff_of_subset (sub i hi)];exact Nat.sub_le_sub_left (many i hi) _) v) ?_
    simpa using hitCost
  obtain ⟨W,wt,wv,all⟩ := escape T J (fun i => T\L i) v cost
  refine ⟨Us,sel,W,wt,wv,fun i hi => ?_⟩
  obtain ⟨z,hz,out⟩ := all i hi
  have yes : z∈L i := by by_contra no;exact out (mem_sdiff.mpr ⟨wt hz,no⟩)
  obtain ⟨l,hl,rfl⟩ := mem_image.mp yes
  exact ⟨l,hl,hz⟩

theorem sum_subset [AddCommGroup G] {s : ℕ} {Us Ss : List (Finset G)} (sel : chosen s Us Ss) :
    Us.sum ⊆ Ss.sum := by
  induction sel with
  | nil => rfl
  | cons h _ ih => exact add_subset_add h.1 ih

#print axioms hit
#print axioms sum_subset

end Green39ManyListSelections
