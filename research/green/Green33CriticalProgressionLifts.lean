import Green33RobustCyclicLift
import Green33DivisibleOrder

/-! A critical progression lift with arbitrarily large kernel and strict coverage after all slides. -/

open Finset Filter Green33RobustLayers Green33LayerSlides Green33StrictReduction
open scoped Pointwise Topology
namespace Green33RobustLifts

/-- The square kernel can grow faster than any prescribed function of the
quotient order. Each occupied layer is one progression of the same length,
and every choice of phases gives a strict basis at the critical coefficient. -/
theorem green_iff_robust_progressions : OrdinaryLimit ↔
    ∀ D:ℕ+, ∀ F:ℕ→ℕ, ∃ m:ℕ→ℕ+, ∃ A:∀ i,Finset (ZMod (m i)), ∃ l:ℕ→ℕ,
      Tendsto (fun i => (m i).val) atTop atTop ∧ (∀ i,D.val∣(m i).val) ∧
      (∀ i,i+1≤l i ∧ F (m i).val<(width (A i).card (l i)).val) ∧
      (∀ i h,StrictCover (displaced (projection (m i) (squareOrder (width (A i).card (l i))))
        (basis (A i) (l i)) h)) ∧
      Tendsto (fun i => ((basis (A i) (l i)).card:ℝ)/
        Real.sqrt ((m i*squareOrder (width (A i).card (l i))).val)) atTop (𝓝 (Real.sqrt 2)) := by
  constructor
  · intro green D F
    have ex (i:ℕ):∃ m:ℕ+,i ≤ m.val ∧ D.val∣m.val ∧ ∃ A:Finset (ZMod m),StrictCover A ∧
        |(A.card:ℝ)/Real.sqrt m-Real.sqrt 2|<1/((i:ℝ)+1) := by
      obtain ⟨m,big,d,A,strict,close⟩:=frequently_atTop.mp
        (Green33DivisibleOrder.green_iff_divisible_strict.mp green D (1/((i:ℝ)+1)) (by positivity))
        (Nat.succPNat i)
      exact ⟨m,(Nat.le_succ i).trans big,d,A,strict,close⟩
    choose m ge d A strict close using ex
    let l (i:ℕ):ℕ:=i+1+F (m i).val
    have large (i:ℕ):i+1≤l i:=by dsimp [l];omega
    have pos (i:ℕ):0<l i:=by have := large i;omega
    have far (i:ℕ):F (m i).val<(width (A i).card (l i)).val:=by
      change _<(A i).card.factorial*l i+1
      have size:=Nat.mul_le_mul_right (l i) (Nat.factorial_pos (A i).card)
      change 1*l i≤(A i).card.factorial*l i at size
      rw [one_mul] at size
      dsimp [l] at size ⊢
      omega
    have seed:Tendsto (fun i=>((A i).card:ℝ)/Real.sqrt (m i)) atTop (𝓝 (Real.sqrt 2)):=by
      apply tendsto_iff_dist_tendsto_zero.mpr
      simpa only [Real.dist_eq] using squeeze_zero (fun _=>abs_nonneg _) (fun i=>(close i).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    have loss:Tendsto (fun i=>((A i).card.factorial:ℝ)/(width (A i).card (l i):ℝ)) atTop (𝓝 0):=by
      apply squeeze_zero (fun _=>by positivity) _ tendsto_one_div_add_atTop_nhds_zero_nat
      intro i
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      have bound:=Nat.mul_le_mul_left (A i).card.factorial (large i)
      have realBound:((A i).card.factorial:ℝ)*((i:ℝ)+1)≤((A i).card.factorial:ℝ)*(l i:ℝ):=by
        exact_mod_cast bound
      change _≤1*(((A i).card.factorial*l i+1:ℕ):ℝ)
      push_cast
      linarith
    refine ⟨m,A,l,tendsto_atTop_mono ge tendsto_id,d,fun i=>⟨large i,far i⟩,fun i=>all_slides _ (strict i) _,?_⟩
    have result:=seed.mul (loss.const_add 1)
    simp only [add_zero,mul_one] at result
    exact result.congr fun i => (basis_ratio (A i) (pos i)).symm
  · intro witnesses
    obtain ⟨m,A,l,grow,_,_,robust,size⟩:=witnesses 1 (fun _=>0)
    intro ε ep
    apply frequently_atTop.mpr
    intro R
    obtain ⟨i,big,close⟩:=((grow.eventually (eventually_ge_atTop R.val)).and
      (Metric.tendsto_nhds.mp size ε ep)).exists
    let N:=m i*squareOrder (width (A i).card (l i))
    let T:=basis (A i) (l i)
    have high:R≤N:=by
      apply big.trans
      exact Nat.le_mul_of_pos_right _ (squareOrder _).pos
    have strict:=robust i (fun _=>0)
    have zero:displaced (projection (m i) _) T (fun _=>0)=T:=by simp [displaced]
    rw [zero] at strict
    refine ⟨N,high,T,eq_univ_of_forall (fun x=>?_),?_⟩
    · obtain ⟨a,ha,b,hb,_,rfl⟩:=strict x
      exact add_mem_add ha hb
    · rw [Real.dist_eq] at close
      convert close using 1
      norm_cast
#print axioms green_iff_robust_progressions
end Green33RobustLifts
