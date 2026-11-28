import Green33RobustCyclicThirds
import Green33StrictReduction

/-! Recovering Green's critical basis from robust bases at the larger index-three coefficient. -/
open Finset Filter Green33StrictReduction Green33RobustLayers
open scoped Pointwise Topology
namespace Green33RobustThirds

private theorem coefficient : Real.sqrt (8/3)*Real.sqrt 3=2*Real.sqrt 2 := by
  rw [Real.sqrt_div (by norm_num : (0:ℝ)≤8),div_mul_cancel₀ _ (by positivity),
    show (8:ℝ)=4*2 by norm_num,Real.sqrt_mul (by norm_num : (0:ℝ)≤4)]
  norm_num

private theorem scale (k q:ℝ) (qp:0<q) :
    k/Real.sqrt (3*q)*Real.sqrt 3=k/Real.sqrt q := by
  rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤3)]
  field_simp


/-- Any limiting coefficient of three-layer robust cyclic bases is at least
√(8/3), without a hypothesis on Green's conjecture. -/
theorem coefficient_floor (q:ℕ→ℕ+) (T:∀ i,Finset (ZMod (3*(q i).val))) (c:ℝ)
    (grow:Tendsto (fun i => (q i).val) atTop atTop)
    (robust:∀ i,Robust (m:=3) (thirdsProjection (q i)) (T i))
    (limit:Tendsto (fun i => ((T i).card:ℝ)/Real.sqrt (3*(q i:ℝ))) atTop (𝓝 c)) :
    Real.sqrt (8/3)≤c := by
  have lower:Tendsto (fun i => Real.sqrt ((8-8/(q i:ℝ))/3)) atTop (𝓝 (Real.sqrt (8/3))) := by
    have zero:=(tendsto_const_div_atTop_nhds_zero_nat (8:ℝ)).comp grow
    simpa using (((tendsto_const_nhds (x:=(8:ℝ))).sub zero).div_const 3).sqrt
  apply le_of_tendsto_of_tendsto' lower limit
  intro i
  have qp:0<(q i:ℝ):=by exact_mod_cast (q i).pos
  have bound:8*(q i:ℝ)≤((T i).card:ℝ)^2+8:=by exact_mod_cast cyclic_bound _ _ (robust i)
  apply (Real.sqrt_le_left (by positivity)).mpr
  rw [div_pow,Real.sq_sqrt (by positivity),div_le_div_iff₀ (by norm_num) (by positivity)]
  calc
    (8-8/(q i:ℝ))*(3*(q i:ℝ))=3*(8*(q i:ℝ)-8) := by field_simp
    _ ≤ _ := by linarith
#print axioms coefficient_floor

/-- Green 33 holds exactly when cyclic bases resilient to every independent
translation of the three residue classes attain coefficient √(8/3). -/
theorem green_iff_robust_thirds : OrdinaryLimit ↔
    ∃ q:ℕ→ℕ+, ∃ T:∀ i,Finset (ZMod (3*(q i).val)),
      Tendsto (fun i => (q i).val) atTop atTop ∧
      (∀ i,Robust (m:=3) (thirdsProjection (q i)) (T i)) ∧
      Tendsto (fun i => ((T i).card:ℝ)/Real.sqrt (3*(q i:ℝ))) atTop (𝓝 (Real.sqrt (8/3))) := by
  constructor
  · intro green
    have ex (i:ℕ):∃ q:ℕ+, i≤q.val ∧ ∃ B:Finset (ZMod q), B+B=univ ∧
        |(B.card:ℝ)/Real.sqrt q-Real.sqrt 2|<1/((i:ℝ)+1) := by
      obtain ⟨q,big,B,full,close⟩:=frequently_atTop.mp (green (1/((i:ℝ)+1)) (by positivity)) (Nat.succPNat i)
      exact ⟨q,(Nat.le_succ i).trans big,B,full,close⟩
    choose q ge B full close using ex
    have lim:Tendsto (fun i => ((B i).card:ℝ)/Real.sqrt (q i)) atTop (𝓝 (Real.sqrt 2)) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      simpa only [Real.dist_eq] using squeeze_zero (fun _=>abs_nonneg _) (fun i=>(close i).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    choose T robust size using fun i => lift_basis (q i) (B i) (full i)
    refine ⟨q,T,tendsto_atTop_mono ge tendsto_id,robust,?_⟩
    have result:=(lim.const_mul 2).div_const (Real.sqrt 3)
    rw [←coefficient,mul_div_cancel_right₀ _ (by positivity)] at result
    apply result.congr
    intro i
    rw [size i,Nat.cast_mul,Nat.cast_ofNat,Real.sqrt_mul (by norm_num : (0:ℝ)≤3)]
    ring
  · rintro ⟨q,T,grow,robust,lim⟩ ε ep
    let a (i:ℕ):ℝ:=((T i).card:ℝ)/Real.sqrt (q i)
    have alim:Tendsto a atTop (𝓝 (2*Real.sqrt 2)) := by
      have v:=lim.mul_const (Real.sqrt 3)
      rw [coefficient] at v
      exact v.congr fun i => scale _ _ (by exact_mod_cast (q i).pos)
    have sq8:(2*Real.sqrt 2)^2=8:=by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
    have gap:∀ᶠ i in atTop,(a i)^2<9 := (alim.pow 2).eventually_lt_const (by rw [sq8];norm_num)
    have small:∀ᶠ i in atTop,((T i).card:ℝ)^2<9*(q i:ℝ) := by
      filter_upwards [gap] with i hi
      change (((T i).card:ℝ)/Real.sqrt (q i))^2<9 at hi
      rw [div_pow,Real.sq_sqrt (by positivity),div_lt_iff₀ (by exact_mod_cast (q i).pos)] at hi
      exact hi
    have lower:Tendsto (fun i => Real.sqrt (2-2/(q i:ℝ))) atTop (𝓝 (Real.sqrt 2)) := by
      have zero:=(tendsto_const_div_atTop_nhds_zero_nat (2:ℝ)).comp grow
      simpa using ((tendsto_const_nhds (x:=(2:ℝ))).sub zero).sqrt
    have upper:Tendsto (fun i => (a i+Real.sqrt ((a i)^2-8))/2) atTop (𝓝 (Real.sqrt 2)) := by
      have up:=(alim.add (((alim.pow 2).sub_const 8).sqrt)).div_const 2
      simpa [sq8] using up
    apply frequently_atTop.mpr
    intro R
    obtain ⟨i,⟨⟨big,ok⟩,lo⟩,hi⟩:=((((grow.eventually (eventually_ge_atTop R.val)).and small).and
      (lower.eventually_const_lt (show Real.sqrt 2-ε<Real.sqrt 2 by linarith))).and
      (upper.eventually_lt_const (show Real.sqrt 2<Real.sqrt 2+ε by linarith))).exists
    obtain ⟨B,full,lb,ub⟩:=extract_basis (q i) (T i) (robust i) ok
    refine ⟨q i,big,B,full,abs_lt.mpr ⟨?_,?_⟩⟩
    · linarith
    · change (a i+Real.sqrt ((a i)^2-8))/2<Real.sqrt 2+ε at hi
      change _≤(a i+Real.sqrt ((a i)^2-8))/2 at ub
      linarith
#print axioms green_iff_robust_thirds
end Green33RobustThirds
