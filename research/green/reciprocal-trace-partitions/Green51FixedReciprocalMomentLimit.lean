import Green51NormalizedReciprocalMoment

/-! # The leading reciprocal moment at every fixed cube order -/

open scoped Pointwise

open Finset Filter Green51FibreBalance
open scoped Topology Classical

namespace Green51ReciprocalCubes

theorem fixed_order_limit (s : ℕ) (K : ℕ → Type*) [∀ n, Field (K n)]
    [∀ n, CharP (K n) 2] [∀ n, Algebra F (K n)] [∀ n, Fintype (K n)]
    (grow : Tendsto (fun n => Fintype.card (K n)) atTop atTop)
    (c : ∀ n,K n) (nonzero : ∀ n,c n≠0) :
    Tendsto (fun n => (moment (s+1) (c n):ℝ)/(Fintype.card (K n):ℝ)^(s+1))
      atTop (𝓝 ((2:ℝ)^(s+1)-2)) := by
  let q : ℕ → ℕ := fun n => Fintype.card (K n)
  let err : ℕ → ℝ := fun n => (2:ℝ)^(s+1)*(exceptionalCount (K n) (s+1):ℝ)/(q n:ℝ)^(s+1)
  have E : Tendsto err atTop (𝓝 0) :=
    squeeze_zero (fun n => by dsimp [err];positivity)
      (fun n => exceptional_density (K := K n) s)
      ((tendsto_const_div_atTop_nhds_zero_nat ((2:ℝ)^(2*s+1))).comp grow)
  have D : Tendsto (fun n => 1-1/(q n:ℝ)) atTop (𝓝 1) := by
    simpa only [sub_zero,Function.comp_apply,q] using (tendsto_const_nhds (x := (1:ℝ))).sub
      ((tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp grow)
  have L := ((((ratio_loss (s+1)).comp grow).sub (tendsto_const_nhds (x := (1:ℝ)))).add E).div D one_ne_zero
  simp only [add_zero,div_one,Function.comp_apply] at L
  rw [show (2:ℝ)^(s+1)-1-1=2^(s+1)-2 by ring] at L
  apply L.congr'
  filter_upwards [tendsto_atTop.1 grow (2^(s+1))] with n room
  have card : (1:ℝ) < (q n:ℝ) := by exact_mod_cast (Fintype.one_lt_card (α := K n))
  have denom : (1:ℝ)-1/(q n:ℝ)≠0 :=
    sub_ne_zero.mpr (ne_of_gt ((div_lt_one (by linarith : (0:ℝ)<q n)).mpr card))
  apply (div_eq_iff denom).mpr
  rw [mul_comm ((moment (s+1) (c n):ℝ)/(Fintype.card (K n):ℝ)^(s+1))]
  exact (normalized_moment (s+1) (nonzero n) room).symm

end Green51ReciprocalCubes

#print axioms Green51ReciprocalCubes.fixed_order_limit
