import Green51MixedRowCounts

/-! # Recovering the conditional sampling likelihood by normalizing a query row -/

open scoped Pointwise

namespace Green51HiddenQuotientExperiments
open Finset Green53BasisHoles Green51FixedCodimensionFlats Green51FlatMultiplicityLaw Green51AffineCountConcentration Green51HiddenFlatSampling
open scoped Classical

noncomputable def density {d h : ℕ} (r : ℕ) (F : Finset (Finset (Cube d))) (z : Fin h → Cube d) : ℝ :=
  ((hits F z).card:ℝ)/((inside r)^h*(F.card:ℝ))
noncomputable def tv {d : ℕ} (r h : ℕ) (D : Finset (Cube d)) := variation (fun z : Fin h → Cube d =>
  density r (survivors r D) z)
noncomputable def normalizedRow {n k h : ℕ} (r : ℕ) (a : Fin k → Cube (n+r)) (z : Fin h → Cube (n+r)) :=
  complete r (a,z)/completeMean (n+r) r k h

theorem inside_mass (n r h : ℕ) : pop n r h*(inside r)^h=((2:ℝ)^n)^h := by
  rw [pop,←mul_pow,pow_add,inside]
  congr 1
  field_simp

theorem order_positive (n k : ℕ) {r : ℕ} (hr : 0< r) : 0< fullMean n r k := by
  letI : Nonempty (Carrier (n+r) r) := ⟨graphCarrier (0:Hom n r)⟩
  exact mul_pos (by exact_mod_cast Fintype.card_pos (α:=Carrier (n+r) r)) (pow_pos (clear_pos hr) _)

theorem row_average {n r k h : ℕ} (hr : 0< r) (a : Fin k → Cube (n+r)) :
    average (normalizedRow (h:=h) r a)=(tally r (univ.image a):ℝ)/fullMean n r k := by
  have popsize : (Fintype.card (Fin h → Cube (n+r)):ℝ)=pop n r h := by
    simp [Cube,pop,Fintype.card_fun,ZMod.card]
  have expand : completeMean (n+r) r k h=fullMean n r k*(inside r)^h := by
    unfold completeMean fullMean weight;ring
  unfold average normalizedRow
  simp_rw [complete_at_row]
  rw [←sum_div,row_sum,popsize,expand,←inside_mass n r h]
  have pp : 0< pop n r h := by unfold pop;positivity
  have ip : 0<(inside r)^h := by unfold inside;positivity
  field_simp [pp.ne',ip.ne',(order_positive n k hr).ne']
  <;>ring

theorem row_distance {n r k h : ℕ} (hr : 0< r) (a : Fin k → Cube (n+r)) :
    variation (fun z : Fin h → Cube (n+r) => normalizedRow r a z/average (normalizedRow (h:=h) r a))=
      tv r h (univ.image a) := by
  have expand : completeMean (n+r) r k h=fullMean n r k*(inside r)^h := by unfold completeMean fullMean weight;ring
  unfold tv
  congr 1
  funext z
  rw [row_average hr]
  unfold normalizedRow density
  rw [complete_at_row,expand]
  change _=_/(_*(tally r (univ.image a):ℝ))
  by_cases e : tally r (univ.image a)=0
  · simp [e]
  · have ip : 0<(inside r)^h := by unfold inside;positivity
    have nz : (tally r (univ.image a):ℝ)≠0 := by exact_mod_cast e
    field_simp [(order_positive n k hr).ne',ip.ne',nz]
    <;>ring

end Green51HiddenQuotientExperiments

#print axioms Green51HiddenQuotientExperiments.inside_mass
#print axioms Green51HiddenQuotientExperiments.order_positive
#print axioms Green51HiddenQuotientExperiments.row_average
#print axioms Green51HiddenQuotientExperiments.row_distance
