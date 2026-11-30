import Green51AveragedFlatVariance
import Green51RelabelledGraphCounts
import Green51RankLayerWeights

/-! # Transferring the relative variance to the complete family of flat carriers -/

open scoped Pointwise

namespace Green51AffineCountConcentration
open Finset Green53BasisHoles Green51FlatMultiplicityLaw Green51FixedCodimensionFlats
open scoped Classical

theorem relative_variance {W : Type*} [Fintype W] (v : W → ℝ) {m e : ℝ} (mp : 0< m)
    (first : ∑ a : W,v a=(Fintype.card W:ℝ)*m)
    (second : ∑ a : W,(v a)^2≤(Fintype.card W:ℝ)*m^2*(1+e)) :
    ∑ a : W,(v a/m-1)^2≤(Fintype.card W:ℝ)*e := by
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos mp)
  rw [mul_sum]
  have expand (a : W) : m^2*(v a/m-1)^2=(v a)^2-2*m*v a+m^2 := by field_simp;ring
  simp_rw [expand]
  rw [sum_add_distrib,sum_sub_distrib,←mul_sum,first]
  simp only [sum_const,card_univ,nsmul_eq_mul]
  nlinarith only [second]

noncomputable def excess (n r k : ℕ) : ℝ :=
  (r:ℝ)*(2:ℝ)^(r*r)/(graphMean n r k)^(1/(r:ℝ))

theorem graph_relative (n k : ℕ) {r : ℕ} (hr : 0< r) (large : 1≤ graphMean n r k) :
    ∑ a : Fin k → Cube (n+r),(graphCount a/graphMean n r k-1)^2≤ pop n r k*excess n r k := by
  let v := fun a : Trial n r k => ((witnesses graph a).card:ℝ)
  have fst : ∑ a : Trial n r k,v a=(Fintype.card (Trial n r k):ℝ)*graphMean n r k := by
    rw [sample_count];exact first_moment n r k
  have snd : ∑ a : Trial n r k,(v a)^2≤(Fintype.card (Trial n r k):ℝ)*(graphMean n r k)^2*(1+excess n r k) := by
    rw [sample_count,show (∑ a : Trial n r k,(v a)^2)=_ from second_moment n k hr]
    have b := rank_excess n k large
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left b (show 0≤ pop n r k*((clear r)^k)^2*family n r by unfold pop family;positivity)
      _ = _ := by unfold excess graphMean family;ring
  have var := relative_variance v (expected_pos n k hr) fst snd
  rw [sample_count] at var
  have eq := Equiv.sum_comp (splitTuple n r k) (fun a => (v a/graphMean n r k-1)^2)
  exact eq.le.trans var

noncomputable def fullMean (n r k : ℕ) := (Fintype.card (Carrier (n+r) r):ℝ)*(clear r)^k

theorem full_relative_mean {n r k : ℕ} (hr : 0< r) (a : Fin k → Cube (n+r)) :
    (∑ g : Motion (n+r),graphCount ((tupleMotion k g).symm a)/graphMean n r k)=
      (Fintype.card (Motion (n+r)):ℝ)*((tally r (univ.image a):ℝ)/fullMean n r k) := by
  rw [←sum_div,average_graph_count]
  letI : Nonempty (Carrier (n+r) r) := ⟨graphCarrier (0:Hom n r)⟩
  have fp : (0:ℝ)< Fintype.card (Carrier (n+r) r) := by exact_mod_cast Fintype.card_pos (α:=Carrier (n+r) r)
  rw [map_count]
  unfold fullMean graphMean
  push_cast
  field_simp [(clear_pos hr).ne',fp.ne']
  <;> ring

end Green51AffineCountConcentration

#print axioms Green51AffineCountConcentration.relative_variance
#print axioms Green51AffineCountConcentration.graph_relative
#print axioms Green51AffineCountConcentration.full_relative_mean
