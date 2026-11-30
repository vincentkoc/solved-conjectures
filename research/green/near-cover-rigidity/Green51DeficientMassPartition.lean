import Green51DeficientMassSamples
import Green51SelectedMassRate

/-! # A one-summand exponential estimate for simultaneous deficiencies -/

open scoped Pointwise

open Finset Real Green51EmptyBinFrontier Green51NearTilingMenus
namespace Green51NearCoverRigidity
open scoped Classical Pointwise
variable {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]

theorem flagged_partition (A : Finset G) (ap : A.Nonempty) {b : ℕ} (ord : Fintype.card G=b*A.card)
    {t s : ℝ} (tp : 0<t) (tu : t≤1) (sp : 0< s) (S : Finset ℕ) (v : ℝ) :
    ((flagged A b (share t) S v).card:ℝ)*((t/A.card)^b*((penalty t)^(share t*b)*exp (-s*(v*b))))≤
      (t*exp t*adjustment s (event_mass t S))^b := by
  have ap' := card_pos.mpr ap
  have ar : (0:ℝ)<A.card := by exact_mod_cast ap'
  obtain ⟨yp,yu⟩ := penalty_range tp tu
  have pos (j : ℕ) : 0≤doubly_tilted t S s j := by
    unfold doubly_tilted hole_weight;split <;> exact mul_nonneg (by positivity) (mask_positive _ _ _).le
  have cap := partition_bound A ap ord (div_pos tp ar) _ pos
  have rhs := pow_le_pow_left₀ (show 0≤polynomial (t/A.card) A.card (doubly_tilted t S s) by
    unfold polynomial;exact sum_nonneg (fun j _ => mul_nonneg (by positivity) (mul_nonneg (by positivity) (pos _))))
    (poly_upper tp ap' S s) b
  apply le_trans _ (cap.trans rhs)
  rw [←nsmul_eq_mul,←sum_const]
  unfold partition
  apply (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (fun B _ => mem_powerset.mpr (subset_univ B))
    (fun B _ _ => mul_nonneg (by positivity) (prod_nonneg (fun x _ => rpow_nonneg (pos _) _))))
  intro B hb
  obtain ⟨⟨sz,miss⟩,under⟩ := mem_flagged.mp hb
  rw [double_product tp,sz]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul _ _ (exp_pos _).le (rpow_nonneg yp.le _)
  · exact rpow_le_rpow_of_exponent_ge yp yu ((div_le_iff₀ ar).mpr miss)
  · exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left ((div_le_iff₀ ar).mpr under) (neg_nonpos.mpr sp.le))

theorem single_count (A : Finset G) (ap : A.Nonempty) {b : ℕ} (ord : Fintype.card G=b*A.card)
    {t s : ℝ} (tp : 0<t) (tu : t≤1) (sp : 0< s) (S : Finset ℕ) (v : ℝ) :
    ((flagged A b (share t) S v).card:ℝ)≤((A.card:ℝ)*event_factor t s (event_mass t S) v)^b := by
  have cap := flagged_partition A ap ord tp tu sp S v
  have ar : (0:ℝ)<A.card := by exact_mod_cast card_pos.mpr ap
  have yp := (penalty_range tp tu).1
  have pow : (penalty t)^(share t*(b:ℝ))=((penalty t)^(share t))^b := by
    rw [←rpow_natCast,←rpow_mul yp.le]
  rw [pow,show -s*(v*(b:ℝ))=b*(-s*v) by ring,exp_nat_mul,←mul_pow,←mul_pow] at cap
  have pos := mul_pos (div_pos tp ar) (mul_pos (rpow_pos_of_pos yp (share t)) (exp_pos (-s*v)))
  apply ((le_div_iff₀ (pow_pos pos b)).mpr cap).trans_eq
  rw [←div_pow]
  congr 1
  unfold event_factor
  field_simp

end Green51NearCoverRigidity

#print axioms Green51NearCoverRigidity.flagged_partition
#print axioms Green51NearCoverRigidity.single_count
