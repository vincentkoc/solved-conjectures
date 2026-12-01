import Green51FrobeniusSeriesObservations
import Green51OcticModelDensity
import Green51JointTranslationLimit

/-! # Uniform zero-fibre density of Frobenius observations -/

open scoped Pointwise

open Filter Finset Green51FibreBalance Green51TwistedGraphs Green51QuarticGraphs
open scoped Classical Topology BigOperators

namespace Green51ReducedTrace

variable {V : Type*} [AddCommGroup V] [Module F V] [Fintype V] [Fintype (Module.Dual F V)]

theorem model_neutral {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]
    (r : ℕ) (D : ℕ → K →ₗ[F] V) (A B : K →ₗ[F] V) {ε : ℝ} (pos : 0 < ε)
    (bound : ∀ c : ℕ → K, -ε < shearMean r c) :
    (1:ℝ)/(Fintype.card (Module.Dual F V):ℝ)-ε ≤
      mass (fun p : (K×K)×K => series r D p.1.1+A p.1.2+B p.2) 0 := by
  classical
  apply mass_zero_lower _ pos.le
  intro l
  rw [series_character]
  simp only [Fintype.card_prod,Nat.cast_mul,Int.cast_mul]
  by_cases ha : coefficient A l=0 <;> by_cases hb : coefficient B l=0
  all_goals simp only [ha,hb,ite_true,ite_false,Int.cast_natCast,Int.cast_zero,mul_zero,zero_mul,zero_div]
  all_goals try exact neg_nonpos.mpr pos.le
  have q : 0 < (Fintype.card K:ℝ) := by exact_mod_cast Fintype.card_pos
  exact (bound (fun j => coefficient (D j) l)).le.trans_eq (by
    unfold shearMean
    field_simp [q.ne'])

theorem observed_neutral (r : ℕ) (K : ℕ → Type*) [∀ n,Field (K n)] [∀ n,CharP (K n) 2]
    [∀ n,Algebra F (K n)] [∀ n,Fintype (K n)] (grow : Tendsto (fun n => Fintype.card (K n)) atTop atTop)
    (D : ∀ n,ℕ → K n →ₗ[F] V) (A B : ∀ n,K n →ₗ[F] V) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ n in atTop,(1:ℝ)/(Fintype.card (Module.Dual F V):ℝ)-ε <
      mass (fun p : K n×K n => series r (D n) p.1+A n p.1⁻¹+B n p.2) 0 := by
  have approx := with_translation r K grow (fun n => series r (D n)) (fun n => B n) A
    (fun n l => series_degree r (D n) l) 0
  rw [Metric.tendsto_nhds] at approx
  have half : 0 < ε/2 := by positivity
  filter_upwards [approx _ half,negative_eventually r K grow half] with n ha hb
  rw [Real.dist_eq,sub_zero,abs_lt] at ha
  have lower := model_neutral r (D n) (A n) (B n) half hb
  linarith [ha.1]

end Green51ReducedTrace

#print axioms Green51ReducedTrace.model_neutral
#print axioms Green51ReducedTrace.observed_neutral
