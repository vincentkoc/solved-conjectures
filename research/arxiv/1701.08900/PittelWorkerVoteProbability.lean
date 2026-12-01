import PittelSharpMultiplicityCriterion
import PittelTwoFirmVotes

/-! Uniform strict preference orders are fair between any two distinct firms. -/

set_option pp.fullNames true
open Finset
open scoped Classical

namespace Arxiv.«1701.08900».RankPatterns

noncomputable def relabelOrder {n : ℕ} (i k : Fin n) :
    Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) where
  toFun p := (Equiv.swap i k).trans p
  invFun p := (Equiv.swap i k).trans p
  left_inv p := by apply Equiv.ext; intro x; simp
  right_inv p := by apply Equiv.ext; intro x; simp

theorem avg_add {T : Type*} [Fintype T] (f g : T → ℝ) :
    avg (fun x => f x+g x)=avg f+avg g := by simp [avg,Finset.sum_add_distrib,add_div]

theorem single_vote {n : ℕ} (i k : Fin n) (hik : i≠k) :
    avg (fun p : Equiv.Perm (Fin n) => if p i≤p k then (1:ℝ) else 0)=1/2 := by
  let f := fun p : Equiv.Perm (Fin n) => if p i≤p k then (1:ℝ) else 0
  let e := relabelOrder i k
  have h (p : Equiv.Perm (Fin n)) : f p+f (e p)=1 := by
    have ne := p.injective.ne hik
    simp only [f,e,relabelOrder,Equiv.coe_fn_mk,Equiv.trans_apply,Equiv.swap_apply_left,Equiv.swap_apply_right]
    split_ifs <;> norm_num <;> omega
  have H := avg_add f (fun p => f (e p))
  simp only [h,avg_const,avg_equiv e f] at H
  change avg f=1/2
  linarith

theorem double_vote {W : Type*} [Fintype W] {n : ℕ} (a b : W) (hab : a≠b) (i k : Fin n) (hik : i≠k) :
    avg (fun w : W → Equiv.Perm (Fin n) =>
      if w a k≤w a i ∧ w b i≤w b k then (1:ℝ) else 0)=1/4 := by
  classical
  let g := fun z : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
    if z.1 k≤z.1 i ∧ z.2 i≤z.2 k then (1:ℝ) else 0
  trans avg g
  · exact avg_two_coords a b hab g
  rw [avg_prod (fun p q : Equiv.Perm (Fin n) =>
    if p k≤p i ∧ q i≤q k then (1:ℝ) else 0)]
  trans avg (fun p : Equiv.Perm (Fin n) => (if p k≤p i then (1:ℝ) else 0)/2)
  · congr 1
    funext p
    by_cases hp : p k≤p i
    · simp only [hp,true_and,if_true]
      exact single_vote i k hik
    · simp [hp,avg_const]
  simp only [avg,←Finset.sum_div]
  have H := single_vote k i hik.symm
  unfold avg at H
  linarith [show (∑ p : Equiv.Perm (Fin n), if p k≤p i then (1:ℝ) else 0)/2 /
    Fintype.card (Equiv.Perm (Fin n)) =
    ((∑ p : Equiv.Perm (Fin n), if p k≤p i then (1:ℝ) else 0) /
    Fintype.card (Equiv.Perm (Fin n)))/2 by ring]

#print axioms Arxiv.«1701.08900».RankPatterns.single_vote
#print axioms Arxiv.«1701.08900».RankPatterns.double_vote

end Arxiv.«1701.08900».RankPatterns
