import WeighingThreeGramEnergy
import Mathlib.Algebra.BigOperators.ModEq

/-! Ternary row norms and the parity of intersections of two row supports. -/

set_option pp.fullNames true

namespace WeighingMatrix.ThreeStability

open Finset Matrix

def Ternary {n : ℕ} (W : Square n) : Prop := ∀ i j,W i j= -1 ∨ W i j=0 ∨ W i j=1

theorem ternary_transpose {n : ℕ} {W : Square n} (h : Ternary W) : Ternary W.transpose :=
  fun i j => h j i

def support {n : ℕ} (W : Square n) (i : Fin n) : Finset (Fin n) := univ.filter (fun j => W i j≠0)

theorem mem_support {n : ℕ} {W : Square n} {i j : Fin n} : j∈support W i ↔ W i j≠0 := by
  simp [support]

def Clean {n : ℕ} (W : Square n) (i : Fin n) := ∀ j,gramError W i j=0

theorem dot_of_clean {n : ℕ} {W : Square n} {i : Fin n} (h : Clean W i) (j : Fin n) :
    ∑ k,W i k*W j k = if i=j then 3 else 0 := by
  have he := h j
  change (W*W.transpose) i j - (3 : Square n) i j=0 at he
  replace he := sub_eq_zero.mp he
  by_cases h' : i=j <;> simpa [mul_apply,Matrix.ofNat_apply,h'] using he

theorem norm_eq_card {n : ℕ} {W : Square n} (ht : Ternary W) (i : Fin n) :
    ∑ k,W i k*W i k=((support W i).card:ℤ) := by
  calc
    _ = ∑ k,if W i k≠0 then (1:ℤ) else 0 := by
      apply sum_congr rfl
      intro k _
      rcases ht i k with h|h|h <;> simp [h]
    _ = _ := by rw [sum_boole]; rfl

theorem clean_card {n : ℕ} {W : Square n} (ht : Ternary W) {i : Fin n} (h : Clean W i) :
    (support W i).card=3 := by
  have he := dot_of_clean h i
  rw [norm_eq_card ht,if_pos rfl] at he
  exact_mod_cast he

theorem dot_parity {n : ℕ} {W : Square n} (ht : Ternary W) (i j : Fin n) :
    (∑ k,W i k*W j k) ≡ ((support W i ∩ support W j).card:ℤ) [ZMOD 2] := by
  let s := support W i ∩ support W j
  have he (k : Fin n) : W i k*W j k ≡ (if k∈s then (1:ℤ) else 0) [ZMOD 2] := by
    rcases ht i k with hi|hi|hi <;> rcases ht j k with hj|hj|hj <;>
      simp [s,mem_support,hi,hj,Int.ModEq]
  have hs := Int.ModEq.sum (s:=univ) (fun k _ => he k)
  rw [sum_boole] at hs
  have hh : univ.filter (fun k => k∈s) = s := by ext; simp
  rw [hh] at hs
  exact hs

theorem intersection_two {n : ℕ} {W : Square n} (ht : Ternary W) {i j : Fin n}
    (h : Clean W i) (hij : i≠j) (hm : (support W i ∩ support W j).Nonempty) :
    (support W i ∩ support W j).card=2 := by
  have hp := dot_parity ht i j
  rw [dot_of_clean h,if_neg hij] at hp
  have hle := card_le_card (inter_subset_left (s₁:=support W i) (s₂:=support W j))
  rw [clean_card ht h] at hle
  have hpos := card_pos.mpr hm
  unfold Int.ModEq at hp
  omega

#print axioms WeighingMatrix.ThreeStability.norm_eq_card
#print axioms WeighingMatrix.ThreeStability.intersection_two

end WeighingMatrix.ThreeStability
