import ThetaRamifiedEulerFactors
import ThetaPrimeConductorProduct

/-! The mixed Euler product admits one uniform truncation estimate for every conductor. -/
namespace Arxiv.«2501.03234».ThetaMixedEulerProduct
open Finset Filter Real ThetaRamifiedEulerFactors ThetaConductorFactorProduct
open ThetaLocalConductorFactor ThetaPrimeConductorProduct ThetaFinitePhaseApproximation
noncomputable section

theorem ram_bounds (t : OddPrime) : 1≤ramValue t^2 ∧ ramValue t^2≤factor t.val := by
  let v := (t.val:ℝ)
  have hv : 1<v := gt_one t
  have hd : 0<v^2-1 := by nlinarith
  have h₀ : 0<v := by linarith
  let r := 1/v^2
  have hr : 0<r := by dsimp [r];positivity
  have hl : r<1 := (div_lt_one (by positivity)).mpr (by nlinarith)
  have eq : ramValue t=1/(1-r) := by
    change 1+1/(v^2-1)=1/(1-1/v^2)
    rw [show 1-1/v^2=(v^2-1)/v^2 by field_simp]
    field_simp <;> ring
  rw [eq]
  have D : 0<1-r := by linarith
  have h₁ : 1≤1/(1-r) := (le_div_iff₀ D).mpr (by linarith)
  constructor
  · simpa using pow_le_pow_left₀ zero_le_one h₁ 2
  · have h : (1/(1-r))^2=(1-r)/(1-r)^3 := by field_simp
    rw [h]
    change _≤(1+3/v^2+1/v^4)/(1-r)^3+v^2/((v-1)^2*(v^2-1)^2)
    apply le_add_of_le_of_nonneg _ (by positivity)
    apply div_le_div_of_nonneg_right _ (by positivity)
    dsimp [r]
    linarith only [show 0≤3/v^2 by positivity,show 0≤1/v^4 by positivity,hr.le]

theorem bounds (q : ℕ) (t : OddPrime) : 1≤localEnergy q t ∧ localEnergy q t≤factor t.val := by
  unfold localEnergy;split_ifs
  · exact ram_bounds t
  · exact ⟨(ThetaConductorFactorProduct.bounds (by exact_mod_cast t.property.2)).1,le_rfl⟩

def law (q : ℕ) : ℝ := ∏' t : OddPrime,localEnergy q t
theorem multipliable (q : ℕ) : Multipliable (localEnergy q) := by
  have h : Summable (fun t : OddPrime => localEnergy q t-1) :=
    ThetaConductorFactorProduct.summable.of_nonneg_of_le (fun t => sub_nonneg.mpr (bounds q t).1)
      (fun t => sub_le_sub_right (bounds q t).2 1)
  simpa only [add_sub_cancel] using Real.multipliable_one_add_of_summable h

theorem partial_bounds (q : ℕ) (s : Finset OddPrime) : 1≤finiteEnergy q s ∧ finiteEnergy q s≤blockEnergy s :=
  ⟨one_le_prod (fun t _ => (bounds q t).1),prod_le_prod (fun t _ => zero_le_one.trans (bounds q t).1)
    (fun t _ => (bounds q t).2)⟩

theorem law_bounds (q : ℕ) : 1≤law q ∧ law q≤productValue :=
  ⟨ge_of_tendsto' (multipliable q).hasProd (fun s => (partial_bounds q s).1),
    le_of_tendsto_of_tendsto' (multipliable q).hasProd product.hasProd (fun s => (partial_bounds q s).2)⟩

theorem increment (q : ℕ) {s t : Finset OddPrime} (hs : s⊆t) :
    0≤finiteEnergy q t-finiteEnergy q s ∧ finiteEnergy q t-finiteEnergy q s≤blockEnergy t-blockEnergy s := by
  let u := t\s
  have L : finiteEnergy q u*finiteEnergy q s=finiteEnergy q t := prod_sdiff hs
  have H : blockEnergy u*blockEnergy s=blockEnergy t := prod_sdiff hs
  have a := partial_bounds q u
  have b := partial_bounds q s
  have z := mul_le_mul (sub_le_sub_right a.2 1) b.2 (zero_le_one.trans b.1) (sub_nonneg.mpr (a.1.trans a.2))
  rw [←L,←H]
  constructor
  · nlinarith only [mul_nonneg (sub_nonneg.mpr a.1) (zero_le_one.trans b.1)]
  · linarith only [z]

theorem uniform {ε : ℝ} (he : 0<ε) : ∀ᶠ s : Finset OddPrime in atTop,∀ q : ℕ,
    |law q-finiteEnergy q s|≤ε := by
  have H : Tendsto blockEnergy atTop (nhds productValue) := product.hasProd
  filter_upwards [H.eventually (Metric.ball_mem_nhds _ he)] with s hs
  intro q
  have A : Tendsto (finiteEnergy q) atTop (nhds (law q)) := (multipliable q).hasProd
  have a := ge_of_tendsto (A.sub_const (finiteEnergy q s)) ((eventually_ge_atTop s).mono (fun t ht => (increment q ht).1))
  have b := le_of_tendsto_of_tendsto (A.sub_const (finiteEnergy q s)) (H.sub_const (blockEnergy s))
    ((eventually_ge_atTop s).mono (fun t ht => (increment q ht).2))
  rw [abs_of_nonneg a]
  have e := (abs_lt.mp (show |blockEnergy s-productValue|<ε from hs)).1
  linarith only [b,e]

#print axioms ram_bounds
#print axioms law_bounds
#print axioms uniform
end
end Arxiv.«2501.03234».ThetaMixedEulerProduct
