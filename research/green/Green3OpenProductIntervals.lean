import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # Products of positive open intervals -/

namespace Green3OpenProductIntervals

open Set

def ProductFree (A : Set ℝ) : Prop := ∀ x∈A, ∀ y∈A, x*y∉A

theorem realize {a b c d z : ℝ} (ab : a<b) (cd : c<d) (lo : a*c<z) (hi : z<b*d) :
    ∃ x∈Ioo a b, ∃ y∈Ioo c d, x*y=z := by
  let f := fun t : ℝ => (a+t*(b-a))*(c+t*(d-c))
  have f0 : f 0=a*c := by simp [f]
  have f1 : f 1=b*d := by simp [f]
  have h : z∈Icc (f 0) (f 1) := ⟨f0.symm ▸ lo.le,f1.symm ▸ hi.le⟩
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc (by norm_num : (0:ℝ)≤1)
    (show ContinuousOn f _ by dsimp [f]; fun_prop) h
  have low : 0<t := ht.1.lt_of_ne (fun e => (ne_of_lt lo) (f0.symm.trans (e.symm ▸ eq)))
  have high : t<1 := ht.2.lt_of_ne (fun e => (ne_of_lt hi) (eq.symm.trans (e ▸ f1)))
  refine ⟨a+t*(b-a),⟨?_,?_⟩,c+t*(d-c),⟨?_,?_⟩,eq⟩
  · nlinarith [mul_pos low (sub_pos.mpr ab)]
  · nlinarith [mul_pos (sub_pos.mpr high) (sub_pos.mpr ab)]
  · nlinarith [mul_pos low (sub_pos.mpr cd)]
  · nlinarith [mul_pos (sub_pos.mpr high) (sub_pos.mpr cd)]

theorem separated {A : Set ℝ} (free : ProductFree A) {a b c d u v : ℝ}
    (ha : 0≤a) (hc : 0≤c) (ab : a<b) (cd : c<d) (uv : u<v)
    (X : Ioo a b⊆A) (Y : Ioo c d⊆A) (Z : Ioo u v⊆A) :
    b*d≤u ∨ v≤a*c := by
  by_contra! bad
  have prod : a*c<b*d := (mul_le_mul_of_nonneg_left cd.le ha).trans_lt (mul_lt_mul_of_pos_right ab (hc.trans_lt cd))
  have overlap : max (a*c) u < min (b*d) v := max_lt (lt_min prod bad.2) (lt_min bad.1 uv)
  obtain ⟨z,hz,zh⟩ := exists_between overlap
  obtain ⟨x,hx,y,hy,eq⟩ := realize ab cd (lt_of_le_of_lt (le_max_left ..) hz)
    (lt_of_lt_of_le zh (min_le_left ..))
  exact free x (X hx) y (Y hy) (eq ▸ Z ⟨lt_of_le_of_lt (le_max_right ..) hz,
    lt_of_lt_of_le zh (min_le_right ..)⟩)

end Green3OpenProductIntervals

#print axioms Green3OpenProductIntervals.separated
