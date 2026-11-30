import QuasiperfectPowerCutoffs

/-! # The quarter-exponent bound for the quasiperfect counting function -/

open Filter Nat Real Finset

namespace QuasiperfectNumbers.DivisorSpacing

private theorem monotone_count : Monotone (fun X ↦ (quasiperfects X).card) := by
  classical
  intro X Y h
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hi,hq⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans h⟩,hq⟩

private theorem all_cutoffs (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ((quasiperfects X).card:ℝ) ≤ C*(X:ℝ)^((2*(j+1)+3:ℕ)/(8*(j+1):ℝ)) := by
  let h := 2*(j+1)+3
  let m := 8*(j+1)
  have hm : 0 < m := by dsimp [m]; omega
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  obtain ⟨T₀,hbound⟩ := eventually_atTop.mp (power_count j)
  have grow : Tendsto (fun X : ℕ ↦ (X:ℝ)^((m:ℝ)⁻¹)) atTop atTop :=
    (tendsto_rpow_atTop (inv_pos.mpr hm')).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨5*2^h,by positivity,?_⟩
  filter_upwards [grow.eventually_ge_atTop (T₀:ℝ),grow.eventually_ge_atTop 1] with X hlarge h1
  let x := (X:ℝ)^((m:ℝ)⁻¹)
  let T := ⌈x⌉₊
  have hx : 1 ≤ x := h1
  have hc : x ≤ T := Nat.le_ceil x
  have hT : T₀ ≤ T := by exact_mod_cast hlarge.trans hc
  have hr : (T:ℝ) ≤ 2*x := by
    have := Nat.ceil_lt_add_one (show 0 ≤ x by linarith)
    dsimp [T]; linarith
  have hX : X ≤ T^m := by
    have hr' : (X:ℝ) ≤ (T:ℝ)^m :=
      (Real.rpow_inv_natCast_pow (Nat.cast_nonneg X) hm.ne').symm.le.trans (pow_le_pow_left₀ (by positivity) hc m)
    exact_mod_cast hr'
  have hc' : ((quasiperfects X).card:ℝ) ≤ 5*(T:ℝ)^h :=
    (show ((quasiperfects X).card:ℝ) ≤ (quasiperfects (T^m)).card by exact_mod_cast monotone_count hX).trans
      (hbound T hT)
  have hpow : x^h = (X:ℝ)^((h:ℝ)/m) := by
    rw [div_eq_inv_mul, Real.rpow_mul_natCast (Nat.cast_nonneg X)]
  calc
    _ ≤ 5*(T:ℝ)^h := hc'
    _ ≤ 5*(2*x)^h := by gcongr
    _ = (5*2^h)*((X:ℝ)^((2*(j+1)+3:ℕ)/(8*(j+1):ℝ))) := by
      rw [mul_pow,hpow]; dsimp [h,m]; push_cast; ring

/-- The quasiperfect specialization of Pollack and Pomerance, Theorem 1.1. -/
theorem quarter_count (ε : ℝ) (hε : 0 < ε) : ∀ᶠ X : ℕ in atTop,
    ((quasiperfects X).card : ℝ) ≤ (X:ℝ)^(1/4+ε) := by
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt hε
  obtain ⟨C,_,hc⟩ := all_cutoffs j
  let r : ℝ := (2*(j+1)+3:ℕ)/(8*(j+1):ℝ)
  have hr : r < 1/4+ε := by
    dsimp [r]; push_cast
    have hp : 0 < (j:ℝ)+1 := by positivity
    have h := (div_lt_iff₀ hp).mp hj
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith
  have grow : Tendsto (fun X : ℕ ↦ (X:ℝ)^(1/4+ε-r)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hr)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hc,grow.eventually_ge_atTop C,eventually_ge_atTop 1] with X h hC hX
  have hx : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  calc
    _ ≤ C*(X:ℝ)^r := h
    _ ≤ (X:ℝ)^(1/4+ε-r)*(X:ℝ)^r := by gcongr
    _ = _ := by rw [← Real.rpow_add hx]; congr 1; ring

/-- The same bound for every sufficiently large real cutoff. -/
theorem quarter_count_real (ε : ℝ) (hε : 0 < ε) : ∀ᶠ x : ℝ in atTop,
    ((quasiperfects ⌊x⌋₊).card : ℝ) ≤ x^(1/4+ε) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (quarter_count ε hε)
  filter_upwards [eventually_ge_atTop (N:ℝ)] with x hx
  apply (hN _ (Nat.le_floor hx)).trans
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le ((Nat.cast_nonneg N).trans hx)) (by positivity)

/-- Literal comparison with the upstream existence statement. -/
theorem original_type : (type_of% QuasiperfectNumbers.exists_quasiperfect) ↔
    ∃ n : ℕ, Quasiperfect n := Iff.rfl

end QuasiperfectNumbers.DivisorSpacing

#print axioms QuasiperfectNumbers.DivisorSpacing.quarter_count
#print axioms QuasiperfectNumbers.DivisorSpacing.quarter_count_real
#print axioms QuasiperfectNumbers.DivisorSpacing.original_type
