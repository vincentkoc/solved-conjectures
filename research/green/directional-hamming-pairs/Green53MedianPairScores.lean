import Green53PairedFrameSplits
import Green53ParityBoxCounts

/-! # Exact median Hamming pairs as simultaneous inequalities -/

open scoped Pointwise

namespace Green53DirectionalPairs
open Finset Green53Threshold Green53WalshSyndromeCounts Green53SparseFrameReadings Green53CorrelatedReadings
open scoped Classical
variable {I J:Type*} [Fintype I] [Fintype J]

def cone (I:Type*) [Fintype I] : Set (EuclideanSpace ℝ (I×Bool)) :=
  {v | ∀ i, |v (i,true)|<v (i,false)}

theorem cone_open : IsOpen (cone I) := by
  have e : cone I=⋂ i:I,{v:EuclideanSpace ℝ (I×Bool) | |v (i,true)|<v (i,false)} := by ext; simp [cone]
  rw [e]
  exact isOpen_iInter_of_finite fun i=>isOpen_lt (PiLp.continuous_apply _ _ _).abs (PiLp.continuous_apply _ _ _)

theorem score_pair (b:I→V J≃ₗ[F]V J) (c:I→V J) (y x:V J) (h:ℝ) (i:I) :
    let v := vectorScore (rows b) (fun p r=>splitWeight b c y p r/h) x
    (-v (i,false)+v (i,true) = ((Fintype.card J:ℝ)-2*(hammingDist (b i x) (c i):ℝ))/h) ∧
    (-v (i,false)-v (i,true) = ((Fintype.card J:ℝ)-2*(hammingDist (b i (x+y)) (c i):ℝ))/h) := by
  classical
  dsimp only
  rw [←one_projection b c i x,←one_projection b c i (x+y)]
  change (- (∑ r∈rows b, _ * (Green51Hadamard.sign (form r x):ℝ)) +
      (∑ r∈rows b, _ * (Green51Hadamard.sign (form r x):ℝ)) = _) ∧
    (- (∑ r∈rows b, _ * (Green51Hadamard.sign (form r x):ℝ)) -
      (∑ r∈rows b, _ * (Green51Hadamard.sign (form r x):ℝ)) = _)
  constructor <;> simp only [←sum_neg_distrib,←sum_sub_distrib,←sum_add_distrib,sum_div] <;>
    apply sum_congr rfl <;> intro r _ <;>
    (try simp only [map_add,Green51Hadamard.sign_add,Int.cast_mul]) <;>
    by_cases e:form r y=0
  all_goals
    have sy : (Green51Hadamard.sign (form r y):ℝ)=(if form r y=0 then 1 else -1) := by
      simp [Green51Hadamard.sign,e]
    simp [splitWeight,orientation,sy,e,show Green51Hadamard.sign 0=1 by decide,div_mul_eq_mul_div] <;> ring

theorem median_pair (b:I→V J≃ₗ[F]V J) (c:I→V J) (y x:V J) {h:ℝ} (hp:0<h) :
    vectorScore (rows b) (fun p r=>splitWeight b c y p r/h) x ∈ cone I ↔
      ∀ i, Fintype.card J/2<hammingDist (b i x) (c i) ∧ Fintype.card J/2<hammingDist (b i (x+y)) (c i) := by
  apply forall_congr'
  intro i
  obtain ⟨orig,shifted⟩ := score_pair b c y x h i
  have neg (z:ℕ) : ((Fintype.card J:ℝ)-2*(z:ℝ))/h<0 ↔ Fintype.card J/2<z := by
    rw [div_neg_iff,sub_neg]
    simp only [hp,not_lt_of_ge hp.le,and_false,false_or,and_true,or_false,false_and]
    exact (show (Fintype.card J:ℝ)<2*(z:ℝ) ↔ Fintype.card J<2*z by norm_cast).trans (by omega)
  rw [←neg,←neg,←orig,←shifted,abs_lt]
  constructor <;> rintro ⟨a,b'⟩ <;> constructor <;> linarith
end Green53DirectionalPairs

#print axioms Green53DirectionalPairs.cone
#print axioms Green53DirectionalPairs.cone_open
#print axioms Green53DirectionalPairs.score_pair
#print axioms Green53DirectionalPairs.median_pair
