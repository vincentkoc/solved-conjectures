import Green51MarkEventArithmetic
import Green51BinomialIntegerMode
import Green51OmissionHyperplaneWindow

/-! # Conditional Bernoulli marks on one cardinality level -/

open scoped Pointwise

namespace Green51ConditionalPlaneRanks
open Finset Green51GrowingOmissionLaw Green51OmissionHyperplaneWindow
open scoped Classical

theorem level_joint {X : Type*} [DecidableEq X] (q : ℝ) (T : Finset X) (k : ℕ)
    (P : Finset X → Prop) :
    prob q T (fun D => D.card=k ∧ P D) =
      (((T.powersetCard k).filter P).card:ℝ)*(q^k*(1-q)^(T.card-k)) := by
  let w := q^k*(1-q)^(T.card-k)
  have same : T.powerset.filter (fun D => D.card=k ∧ P D)=(T.powersetCard k).filter P := by
    ext D
    simp [mem_powersetCard,and_assoc]
  calc
    _ = ∑ D∈T.powerset, if D.card=k ∧ P D then w else 0 := by
      unfold prob Green51GrowingOmissionLaw.expect Green39WeightedSubsetAverage.avg
      apply sum_congr rfl
      intro D _
      by_cases h : D.card=k ∧ P D
      · simp [h,h.1,h.2,w]
      · simp only [if_neg h,mul_zero]
    _ = _ := by rw [← sum_filter,same]; simp [w]

theorem level_mass {X : Type*} [DecidableEq X] (q : ℝ) (T : Finset X) (k : ℕ) :
    prob q T (fun D => D.card=k) = atom T.card k q := by
  have h := level_joint q T k (fun _ => True)
  simpa [atom,mul_assoc] using h

theorem mode_lower {q : ℝ} {n k : ℕ} (lo : 0≤ q) (hi : q<1)
    (mean : ((sites n).card:ℝ)*q=k) (room : k≤(sites n).card) (big : 2≤ k) :
    (1:ℝ)≤4*k*atom (sites n).card k q := by
  have kp : (0:ℝ)< k := by exact_mod_cast (show 0< k by omega)
  have tail := binomial_lower lo hi.le kp n (2*k) (by rw [mean];push_cast;ring_nf;exact le_rfl)
  have freq : (1:ℝ)/2≤ below q n (2*k) := by
    rw [mean] at tail
    have bound : (k:ℝ)/(k:ℝ)^2≤1/2 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos kp) (by norm_num)]
      have g : (2:ℝ)≤ k := by exact_mod_cast big
      nlinarith [mul_nonneg kp.le (sub_nonneg.mpr g)]
    linarith
  let top := atom (sites n).card k q
  have nn : 0≤ top := by dsimp [top,atom];positivity
  rw [binomial_cdf] at freq
  have le : (∑ j∈range ((sites n).card+1), ((sites n).card.choose j:ℝ)*
      (q^j*(1-q)^((sites n).card-j)*(if j<2*k then 1 else 0)))≤
      ∑ j∈range ((sites n).card+1),if j<2*k then top else 0 := by
    apply sum_le_sum
    intro j _
    by_cases h : j<2*k
    · simpa [h,top,atom,mul_assoc] using integer_mode lo hi mean room j
    · simp [h]
  have le' := freq.trans le
  rw [← sum_filter,sum_const,nsmul_eq_mul] at le'
  have bound : ((range ((sites n).card+1)).filter (fun j => j<2*k)).card≤2*k := by
    exact (card_le_card (t:=range (2*k)) (fun j hj => mem_range.mpr (mem_filter.mp hj).2)).trans_eq (card_range _)
  have mass := mul_le_mul_of_nonneg_right (show (((range ((sites n).card+1)).filter (fun j => j<2*k)).card:ℝ) ≤ 2*k by exact_mod_cast bound) nn
  dsimp [top] at *
  linarith

end Green51ConditionalPlaneRanks

#print axioms Green51ConditionalPlaneRanks.level_joint
#print axioms Green51ConditionalPlaneRanks.level_mass
#print axioms Green51ConditionalPlaneRanks.mode_lower
