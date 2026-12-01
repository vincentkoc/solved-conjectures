import PittelRankPatternSupport

/-! Uniform finite averages under relabellings and maps with constant fibre size. -/

set_option pp.fullNames true
open Finset

namespace Arxiv.«1701.08900».RankPatterns

noncomputable def avg {X : Type*} [Fintype X] (f : X → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card X

theorem avg_equiv {X Y : Type*} [Fintype X] [Fintype Y] (e : X ≃ Y) (f : Y → ℝ) :
    avg (fun x => f (e x)) = avg f := by
  simp only [avg,e.sum_comp f,Fintype.card_congr e]

theorem avg_prod {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y → ℝ) :
    avg (fun p : X × Y => f p.1 p.2) = avg (fun x => avg (f x)) := by
  simp only [avg,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,div_eq_mul_inv,
    mul_inv, ← sum_mul]
  ring

theorem sum_fibres {X Y : Type*} [Fintype X] [Fintype Y] (g : X → Y)
    (k : ℕ) (hf : ∀ y, Nat.card {x // g x=y}=k) (f : Y → ℝ) :
    ∑ x, f (g x) = k * ∑ y, f y := by
  classical
  rw [← Fintype.sum_fiberwise g (fun x => f (g x)),mul_sum]
  refine sum_congr rfl (fun y _ => ?_)
  have hy (x : {x // g x=y}) : g x.val=y := x.property
  simp only [hy, sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,hf]

theorem avg_fibres {X Y : Type*} [Fintype X] [Fintype Y] (g : X → Y)
    {k : ℕ} (hk : 0<k) (hf : ∀ y, Nat.card {x // g x=y}=k) (f : Y → ℝ) :
    avg (fun x => f (g x)) = avg f := by
  have hc := sum_fibres g k hf (fun _ => (1:ℝ))
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at hc
  rw [avg,avg,sum_fibres g k hf,hc]
  have hk' : (k:ℝ) ≠ 0 := by positivity
  exact mul_div_mul_left _ _ hk'

theorem avg_pullback {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X]
    (g : X → Y) (same : ∀ a b, Nonempty ({x // g x=a} ≃ {x // g x=b})) (f : Y → ℝ) :
    avg (fun x => f (g x)) = avg f := by
  classical
  let x : X := Classical.arbitrary X
  have hn : Nonempty {z // g z=g x} := ⟨⟨x,rfl⟩⟩
  exact avg_fibres g Nat.card_pos (fun y => Nat.card_congr (same y (g x)).some) f

#print axioms Arxiv.«1701.08900».RankPatterns.avg_prod
#print axioms Arxiv.«1701.08900».RankPatterns.avg_pullback

end Arxiv.«1701.08900».RankPatterns
