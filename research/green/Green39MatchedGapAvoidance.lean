import Green39DisjointGapAssociation
import Green39PackingRectangleUnion
import Mathlib.Logic.Equiv.Fin.Rotate

/-! # Disjoint consecutive spacing pairs and their joint avoidance probability -/

open Finset Green39CompositionPolyaStep Green39DisjointGapAssociation
open Green39PackingRectangleUnion Green39HoleGapMarginal
open scoped Classical

namespace Green39MatchedGapAvoidance

def first {k : ℕ} (i : Fin (k/2)) : Fin k := ⟨2*i.val,by have := i.isLt; omega⟩
def second {k : ℕ} (i : Fin (k/2)) : Fin k := ⟨2*i.val+1,by have := i.isLt; omega⟩

theorem next {k : ℕ} (i : Fin (k/2)) : finRotate k (first i)=second i := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k => exact finRotate_of_lt (show 2*i.val < k by have := i.isLt; omega)

theorem distinct {k : ℕ} (i : Fin (k/2)) : first i ≠ second i := by
  intro eq
  have h := congrArg Fin.val eq
  simp [first,second] at h

def block {k : ℕ} (i : Fin (k/2)) : Finset (Fin k) := {first i,second i}

theorem separated {k : ℕ} {a b : Fin (k/2)} (ne : a≠b) : Disjoint (block a) (block b) := by
  apply disjoint_left.mpr
  intro x hx hy
  have ab : a.val≠b.val := fun eq => ne (Fin.ext eq)
  simp only [block,mem_insert,mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with y | y <;>
    have h := congrArg Fin.val y <;> simp only [first,second] at h <;> omega

def active {k : ℕ} (m : ℕ) (b : ℕ → ℕ) (h : ℕ) (i : Fin (k/2)) (f : Fin k →₀ ℕ) :=
  ∃ l<h, m-b l-1 ≤ f (first i) ∧ b l ≤ f (second i)

noncomputable def safe {k : ℕ} (m : ℕ) (b : ℕ → ℕ) (h : ℕ) (i : Fin (k/2))
    (f : Fin k →₀ ℕ) : ℝ := if active m b h i f then 0 else 1

theorem support {k m h : ℕ} (b : ℕ → ℕ) (i : Fin (k/2)) :
    depends (block i) (safe m b h i) := by
  intro x y eq
  have iff : active m b h i x ↔ active m b h i y := by
    unfold active
    rw [eq (first i) (by simp [block]),eq (second i) (by simp [block])]
  by_cases hx : active m b h i x
  · simp [safe,hx,iff.mp hx]
  · have hy : ¬ active m b h i y := fun hy => hx (iff.mpr hy)
    simp [safe,hx,hy]

theorem descends {k m h : ℕ} (b : ℕ → ℕ) (i : Fin (k/2)) : Antitone (safe m b h i) := by
  intro f g le
  have inc : active m b h i f → active m b h i g := by
    rintro ⟨l,hl,x,y⟩
    exact ⟨l,hl,x.trans (le _),y.trans (le _)⟩
  unfold safe
  split_ifs <;> norm_num
  exact ‹¬ active m b h i g› (inc ‹active m b h i f›)

theorem mean_safe {k m h n : ℕ} (b : ℕ → ℕ) (i : Fin (k/2)) :
    mean n (safe m b h i) =
      1 - ((hit (first i) (second i) n m b h).card : ℝ)/(layer (Fin k) n).card := by
  have : Nonempty (Fin k) := ⟨first i⟩
  have hp : ((layer (Fin k) n).card:ℝ) ≠ 0 := by exact_mod_cast (pos (I:=Fin k) n).ne'
  have filt : (layer (Fin k) n).filter (active m b h i)=hit (first i) (second i) n m b h := by
    ext f
    rw [mem_filter,criterion]
    rfl
  have split := card_filter_add_card_filter_not (s:=layer (Fin k) n) (active m b h i)
  rw [filt] at split
  have cnt : (∑ f ∈ layer (Fin k) n,safe m b h i f) =
      (((layer (Fin k) n).filter (fun f => ¬ active m b h i f)).card:ℝ) := by
    have h := sum_filter (s:=layer (Fin k) n) (fun f => ¬ active m b h i f) (fun _ => (1:ℝ))
    simpa [safe,ite_not] using h.symm
  rw [mean,cnt,eq_sub_iff_add_eq,←add_div,←Nat.cast_add,Nat.add_comm,split,div_self hp]

noncomputable def oneBound (k n m d s : ℕ) : ℝ :=
  1 - (((d+1)*tail k n (m-1):ℕ) - (d*tail k n (m-1+s):ℕ) : ℝ)/(layer (Fin k) n).card

theorem upper {k n m d s : ℕ} (kp : 0<k) (room : 2*m≤n)
    (b : ℕ → ℕ) (order : Monotone b) (inside : b d<m) (gaps : ∀ l<d,s ≤ b (l+1)-b l) :
    mean n (fun f => ∏ i : Fin (k/2),safe m b (d+1) i f) ≤ oneBound k n m d s ^ (k/2) := by
  have : Nonempty (Fin k) := ⟨⟨0,kp⟩⟩
  have one (i : Fin (k/2)) : mean n (safe m b (d+1) i) ≤ oneBound k n m d s := by
    have h := separated_bound (distinct i) room b order d s inside gaps
    rw [Fintype.card_fin] at h
    rw [mean_safe,oneBound]
    apply sub_le_sub_left
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply sub_le_iff_le_add.mpr
    exact_mod_cast h
  have bound := product_bound (I:=Fin k) n (univ : Finset (Fin (k/2))) (block (k:=k)) (safe m b (d+1))
    (fun i => ⟨first i,by simp [block]⟩) (support b) (descends b)
    (fun i f => by unfold safe; split <;> norm_num) (fun _ _ _ _ ne => separated ne)
  refine bound.trans ?_
  calc
    _ ≤ ∏ _i : Fin (k/2), oneBound k n m d s := by
      apply prod_le_prod _ (fun i _ => one i)
      intro i _
      apply div_nonneg _ (Nat.cast_nonneg _)
      apply sum_nonneg
      intro f _
      unfold safe
      split <;> norm_num
    _ = _ := by simp

#print axioms next
#print axioms mean_safe
#print axioms upper

end Green39MatchedGapAvoidance
