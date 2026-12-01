import Green51FixedCardinalityEventBounds

/-! # Uniform convergence of labelled tests with a prescribed cardinality -/

open scoped Pointwise

open Finset Filter Green51BalancedOmissions
open scoped Topology Classical BigOperators

namespace Green51LabelledOmissions

noncomputable def poissonFactor (lam : ℝ) (r : ℕ) : ℝ := lam^r/(r.factorial:ℝ)

theorem poisson_factor_split (lam : ℝ) (b j : ℕ) :
    ((b+j).choose b : ℝ)*poissonFactor lam (b+j) = poissonFactor lam b*poissonFactor lam j := by
  have nf := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right b j)
  rw [Nat.add_sub_cancel_left] at nf
  have rf : ((b+j).choose b:ℝ)*b.factorial*j.factorial=(b+j).factorial := by exact_mod_cast nf
  unfold poissonFactor
  rw [pow_add]
  field_simp
  rw [←rf]
  ring

theorem odd_factor_limit (lam : ℝ) (b : ℕ) :
    Tendsto (fun k : ℕ => ((b+(2*k+1)).choose b:ℝ)*
      (poissonFactor lam (b+(2*k+1))+poissonFactor lam (b+(2*k+1)))) atTop (𝓝 0) := by
  simp_rw [mul_add,poisson_factor_split]
  have odd : Tendsto (fun k : ℕ => 2*k+1) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun k => by dsimp;omega) tendsto_id
  have small : Tendsto (fun k : ℕ => poissonFactor lam (2*k+1)) atTop (𝓝 0) :=
    (Real.summable_pow_div_factorial lam).tendsto_atTop_zero.comp odd
  have h := small.const_mul (poissonFactor lam b)
  simpa only [mul_zero,add_zero] using h.add h

variable {α X X' : ℕ → Type*} [∀ i,Fintype (X i)] [∀ i,Fintype (X' i)]

theorem labelled_layer_limit (D : (i : ℕ) → Finset (α i))
    (Y : (i : ℕ) → X i → Finset (α i)) (Z : (i : ℕ) → X' i → Finset (α i)) (lam : ℝ)
    (subY : ∀ i x,Y i x ⊆ D i) (subZ : ∀ i x,Z i x ⊆ D i)
    (agree : ∀ r,Tendsto (fun i => orderDifference (D i) r (inclusion (Y i)) (inclusion (Z i)))
      atTop (𝓝 0))
    (momY : ∀ r,Tendsto (fun i => orderMoment (Y i) r) atTop (𝓝 (poissonFactor lam r)))
    (momZ : ∀ r,Tendsto (fun i => orderMoment (Z i) r) atTop (𝓝 (poissonFactor lam r)))
    (b : ℕ) (A : (i : ℕ) → Finset (Finset (α i))) (sizes : ∀ i S,S∈A i → S.card=b) :
    Tendsto (fun i => |event_mean (fun x => Y i x∈A i)-event_mean (fun x => Z i x∈A i)|)
      atTop (𝓝 0) := by
  classical
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall (fun i => ha.trans_le (abs_nonneg _))
  · intro a ha
    obtain ⟨k,hk⟩ := ((odd_factor_limit lam b).eventually_lt_const ha).exists
    let r := b+(2*k+1)
    have head : Tendsto (fun i => ∑ j∈range (2*k+1),((b+j).choose b:ℝ)*
        orderDifference (D i) (b+j) (inclusion (Y i)) (inclusion (Z i))) atTop (𝓝 0) := by
      simpa only [mul_zero,sum_const_zero] using tendsto_finsetSum (range (2*k+1))
        (fun j _ => (agree (b+j)).const_mul ((b+j).choose b:ℝ))
    have tail := ((momY r).add (momZ r)).const_mul (r.choose b:ℝ)
    have cap := head.add tail
    rw [zero_add] at cap
    filter_upwards [cap.eventually_lt_const hk] with i hi
    exact (family_difference (D i) (A i) b k (Y i) (Z i) (subY i) (subZ i) (sizes i)).trans_lt hi

end Green51LabelledOmissions

#print axioms Green51LabelledOmissions.poissonFactor
#print axioms Green51LabelledOmissions.poisson_factor_split
#print axioms Green51LabelledOmissions.odd_factor_limit
#print axioms Green51LabelledOmissions.labelled_layer_limit
