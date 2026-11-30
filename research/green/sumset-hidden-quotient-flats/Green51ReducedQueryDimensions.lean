import Green51GraphWitnessMoments

/-! # Positive-query weights in the graph second moment -/

open scoped Pointwise

namespace Green51HiddenQuotientExperiments
open Finset Module Green53BasisHoles Green51FixedCodimensionFlats
open scoped Classical

noncomputable def inside (r : ℕ) : ℝ := 1/(2:ℝ)^r
noncomputable def weight (r k h : ℕ) : ℝ := (clear r)^k*(inside r)^h
noncomputable def population (n r k h : ℕ) := pop n r k*pop n r h

theorem common_density {n r : ℕ} (f g : Hom n r) : ((graph f∩graph g).card:ℝ)=
    (2:ℝ)^(n+r)*(inside r)^2*(2:ℝ)^(r-finrank (ZMod 2) (f-g).range) := by
  let j := finrank (ZMod 2) (f-g).range
  have jn : j≤ n := (f-g).finrank_range_le.trans_eq (finrank_fin_fun ..)
  have jr : j≤ r := (Submodule.finrank_le (f-g).range).trans_eq (finrank_fin_fun ..)
  have reduce (m : ℕ) (hj : j≤ m) : (2:ℝ)^(m-j)=(2:ℝ)^m/(2:ℝ)^j := by
    apply (eq_div_iff (by positivity)).mpr
    rw [←pow_add,Nat.sub_add_cancel hj]
  rw [graph_common_size]
  push_cast
  change (2:ℝ)^(n-j)=_*_*((2:ℝ)^(r-j))
  rw [reduce n jn,reduce r jr,pow_add,inside]
  field_simp
  <;> ring

theorem graph_density {n r : ℕ} (f : Hom n r) : ((graph f).card:ℝ)=(2:ℝ)^(n+r)*inside r := by
  rw [graph_size,pow_add,inside]
  push_cast
  field_simp

theorem trial_density {n r k h : ℕ} (f : Hom n r) :
    ((graph f)ᶜ.card:ℝ)^k*((graph f).card:ℝ)^h=population n r k h*weight r k h := by
  rw [(div_eq_iff (by positivity)).mp (avoid_one f),graph_density]
  unfold population weight pop
  simp only [mul_pow]
  ring

theorem pair_density {n k h r : ℕ} (hr : 0< r) (f g : Hom n r) :
    (((graph f∪graph g)ᶜ.card:ℕ):ℝ)^k*((graph f∩graph g).card:ℝ)^h =
    population n r k h*(weight r k h)^2*
      ((ratio r (r-finrank (ZMod 2) (f-g).range))^k*(2:ℝ)^((r-finrank (ZMod 2) (f-g).range)*h)) := by
  rw [(div_eq_iff (by positivity)).mp (avoid_two hr f g),common_density]
  unfold population weight pop
  simp only [mul_pow,pow_mul]
  ring

end Green51HiddenQuotientExperiments

#print axioms Green51HiddenQuotientExperiments.common_density
#print axioms Green51HiddenQuotientExperiments.graph_density
#print axioms Green51HiddenQuotientExperiments.trial_density
#print axioms Green51HiddenQuotientExperiments.pair_density
