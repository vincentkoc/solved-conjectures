import PittelTwoFirmAssignments

/-! Average the two relevant workers' independent strict preferences. -/

set_option pp.fullNames true
open Finset
open scoped Classical

namespace Arxiv.«1701.08900».RankPatterns

theorem avg_two_coords {W T : Type*} [Fintype W] [Fintype T] [Nonempty T]
    (u v : W) (h : u≠v) (g : T × T → ℝ) :
    avg (fun w : W → T => g (w u,w v))=avg g := by
  classical
  apply avg_pullback (fun w : W → T => (w u,w v))
  intro a b
  let changeAt := fun i : W => if i=u then Equiv.swap a.1 b.1 else Equiv.swap a.2 b.2
  let e := Equiv.piCongrRight changeAt
  refine ⟨Equiv.subtypeEquiv e (fun w => ?_)⟩
  change (w u,w v)=a ↔ (changeAt u (w u),changeAt v (w v))=b
  rw [Prod.ext_iff,Prod.ext_iff]
  simp only [changeAt,if_pos rfl,if_neg h.symm]
  have ha (x y z : T) : Equiv.swap x y z=y ↔ z=x := by
    rw [← (Equiv.swap x y).injective.eq_iff (a:=z) (b:=x),Equiv.swap_apply_left]
  simp only [ha]

def orderOf (b : Fin 2) : Equiv.Perm (Fin 2) := Equiv.swap 0 b

noncomputable def twoOrders : Fin 2 ≃ Equiv.Perm (Fin 2) where
  toFun := orderOf
  invFun p := p 0
  left_inv t := Equiv.swap_apply_left 0 t
  right_inv p := by
    apply Equiv.ext
    intro x
    have hp : p 0 ≠ p 1 := p.injective.ne (by decide)
    fin_cases x
    · exact Equiv.swap_apply_left (0:Fin 2) (p 0)
    · change Equiv.swap 0 (p 0) 1=p 1
      have h₀ := (p 0).isLt
      have h₁ := (p 1).isLt
      by_cases h : p 0=0
      · simp [h]
        omega
      · have h' : p 0=1 := by omega
        simp [h']
        omega

theorem two_votes (x y : ℝ) :
    avg (fun p : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2) =>
      if p.1 1 ≤ p.1 0 ∧ p.2 0 ≤ p.2 1 then y else x)=(3*x+y)/4 := by
  let e := Equiv.prodCongr twoOrders twoOrders
  rw [← avg_equiv e]
  have h (i j : Fin 2) : twoOrders i j=Equiv.swap 0 i j := rfl
  simp [avg,e,h,Fintype.sum_prod_type,Fin.sum_univ_two,Equiv.swap_apply_def]
  ring

theorem worker_cross_average {W : Type*} [Fintype W] (r : Rows 2 W) (f : ℕ → ℝ) :
    weight f r = if r 0 0=r 1 1 ∧ r 1 0=r 0 1 then (3*f 1+f 2)/4 else f 1 := by
  classical
  simp only [weight,two_count]
  split_ifs with h
  · obtain ⟨h₀,h₁⟩ := h
    simp only [Cross,h₀,h₁,true_and]
    have hn : r 1 1≠r 0 1 := by rw [←h₀]; exact (r 0).injective.ne (by decide)
    let g := fun p : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2) =>
      if p.1 1 ≤ p.1 0 ∧ p.2 0 ≤ p.2 1 then f 2 else f 1
    simp only [apply_ite f]
    exact (avg_two_coords _ _ hn g).trans (two_votes _ _)
  · have hc : ∀ w, ¬Cross r w := fun w hc => h ⟨hc.1,hc.2.1⟩
    simp [hc,avg_const]

#print axioms Arxiv.«1701.08900».RankPatterns.avg_two_coords
#print axioms Arxiv.«1701.08900».RankPatterns.worker_cross_average

end Arxiv.«1701.08900».RankPatterns
