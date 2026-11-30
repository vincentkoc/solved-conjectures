import Green39FiniteTestLists
import Green39ThinningInsideSets

/-! # A sparse Cartesian grid inside arbitrarily many independently specified sets -/

open Finset Green39FiniteTestLists
open scoped Classical

namespace Green39ArbitraryTestGrid

universe u
variable {G Z : Type u} [DecidableEq G] [DecidableEq Z]

def fibres (targets : Finset Z) (M : ℕ) : List (Finset G) → (List G → Z) → Prop
  | [],_ => True
  | S::Ss,f => (∀ l∈Green39FiniteTestLists.box Ss,∀ z∈targets,(S.filter fun x => f (x::l)=z).card ≤ M) ∧
      ∀ x∈S,fibres targets M Ss (fun l => f (x::l))

def chosen (s : ℕ) (Us Ss : List (Finset G)) : Prop :=
  List.Forall₂ (fun U S => U⊆S ∧ U.card=s) Us Ss

omit [DecidableEq G] in
theorem chosen_size {s : ℕ} {Us Ss : List (Finset G)} (ok : chosen s Us Ss) :
    (Green39FiniteTestLists.box Us).card=s^Ss.length := by
  induction ok with
  | nil => simp [Green39FiniteTestLists.box]
  | cons h _ ih => simp [Green39FiniteTestLists.box,h.2,ih,pow_succ,mul_comm]

omit [DecidableEq G] in
theorem chosen_subset {s : ℕ} {Us Ss : List (Finset G)} (ok : chosen s Us Ss) :
    Green39FiniteTestLists.box Us ⊆ Green39FiniteTestLists.box Ss := box_subset (ok.imp fun _ _ h => h.1)

theorem select_grid {I : Type u} (Ss : List (Finset G)) (J : Finset I)
    (targets : Finset Z) (f : I → List G → Z) {s H k N M h B : ℕ}
    (sp : 0<s) (kp : 0<k) (fit : s ≤ k) (level : H ≤ s) (np : 0<N)
    (dims : Ss.length ≤ h) (sizes : ∀ S∈Ss,k ≤ S.card ∧ S.card ≤ N)
    (indexCost : J.card*targets.card*N^Ss.length ≤ B)
    (sparse : ∀ i∈J,fibres targets M Ss (f i))
    (cost : (B:ℝ)*(s^(h-1)*M).choose H*((s:ℝ)/k)^H < 1) :
    ∃ Us,chosen s Us Ss ∧ ∀ i∈J,∀ z∈targets,((Green39FiniteTestLists.box Us).filter fun l => f i l=z).card ≤ H^Ss.length := by
  classical
  induction Ss generalizing I with
  | nil =>
    refine ⟨[],List.Forall₂.nil,fun i _ z _ => (card_filter_le ..).trans_eq ?_⟩
    simp [Green39FiniteTestLists.box]
  | cons S Ss ih =>
    obtain ⟨low,high⟩ := sizes S (by simp)
    let K := J ×ˢ S
    let F := fun (p : I×G) (l : List G) => f p.1 (p.2::l)
    have budget : K.card*targets.card*N^Ss.length ≤ B := by
      rw [show K=J ×ˢ S from rfl,card_product]
      apply le_trans _ indexCost
      simp only [List.length_cons,pow_succ]
      calc
        _ ≤ J.card*N*targets.card*N^Ss.length := by gcongr
        _ = _ := by ring
    obtain ⟨Us,sel,per⟩ := ih K F (by simpa using (Nat.le_of_succ_le dims))
      (fun X hx => sizes X (by simp [hx])) budget
      (fun p hp => (sparse p.1 (mem_product.mp hp).1).2 p.2 (mem_product.mp hp).2)
    let D := fun (p : I×Z) => (Green39FiniteTestLists.box Us).biUnion (fun l => S.filter fun x => f p.1 (x::l)=p.2)
    let L := J ×ˢ targets
    have cap (p : I×Z) (hp : p∈L) : (S∩D p).card ≤ s^(h-1)*M := by
      apply (card_le_card inter_subset_right).trans
      calc
        (D p).card ≤ ∑ l∈Green39FiniteTestLists.box Us,(S.filter fun x => f p.1 (x::l)=p.2).card := card_biUnion_le
        _ ≤ ∑ _l∈Green39FiniteTestLists.box Us,M := sum_le_sum fun l hl => (sparse p.1 (mem_product.mp hp).1).1 l
          (chosen_subset sel hl) p.2 (mem_product.mp hp).2
        _ = s^Ss.length*M := by simp [chosen_size sel]
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right sp (by simp only [List.length_cons] at dims;omega))
    have cardL : L.card ≤ B := by
      rw [show L=J ×ˢ targets from rfl,card_product]
      exact (Nat.le_mul_of_pos_right _ (pow_pos np _)).trans indexCost
    have ratio : (s:ℝ)/S.card ≤ (s:ℝ)/k :=
      div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast kp) (by exact_mod_cast low)
    obtain ⟨U,sub,sz,cut⟩ := Green39ThinningInsideSets.select S L D
      (card_pos.mp (kp.trans_le low)) (fit.trans low) level cap (lt_of_le_of_lt (by gcongr) cost)
    refine ⟨U::Us,List.Forall₂.cons ⟨sub,sz⟩ sel,fun i hi z hz => ?_⟩
    rw [Green39FiniteTestLists.filter_cons]
    have eq : ∑ x∈U,((Green39FiniteTestLists.box Us).filter fun l => f i (x::l)=z).card =
        ∑ x∈U∩D (i,z),((Green39FiniteTestLists.box Us).filter fun l => f i (x::l)=z).card := by
      symm
      apply sum_subset inter_subset_left
      intro x hx out
      apply card_eq_zero.mpr
      apply filter_eq_empty_iff.mpr
      intro l hl yes
      exact out (mem_inter.mpr ⟨hx,mem_biUnion.mpr ⟨l,hl,mem_filter.mpr ⟨sub hx,yes⟩⟩⟩)
    rw [eq]
    calc
      _ ≤ ∑ _x∈U∩D (i,z),H^Ss.length := sum_le_sum fun x hx =>
        per (i,x) (mem_product.mpr ⟨hi,sub (mem_inter.mp hx).1⟩) z hz
      _ = (U∩D (i,z)).card*H^Ss.length := by simp
      _ ≤ H*H^Ss.length := Nat.mul_le_mul_right _ (cut (i,z) (mem_product.mpr ⟨hi,hz⟩)).le
      _ = _ := by simp [pow_succ,mul_comm]

#print axioms chosen_size
#print axioms chosen_subset
#print axioms select_grid

end Green39ArbitraryTestGrid
