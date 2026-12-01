import EulerBrickPrimePowerBudget
import EulerBrickCubicSummation

/-! Transfer the two prime-class densities to a height bound for every original Euler hyperbrick. -/

open Finset Filter Real
open scoped Topology
namespace EulerBrick.Height

def MassLaw : Prop := Tendsto (fun N : ℕ => mass N/N) atTop (𝓝 (1/2))

private theorem scaled_mass (law : MassLaw) (d : ℕ) (dp : 0<d) :
    Tendsto (fun k : ℕ => mass ((k/d-3)^2)/(k:ℝ)^2) atTop (𝓝 ((1/2:ℝ)/(d:ℝ)^2)) := by
  have dr : (0:ℝ)<d := by exact_mod_cast dp
  have top : Tendsto (fun k : ℕ => k/d-3) atTop atTop := by
    refine tendsto_atTop.mpr fun b => eventually_atTop.mpr ⟨(b+3)*d,fun k hk => ?_⟩
    have h := (Nat.le_div_iff_mul_le dp).mpr hk
    omega
  have squares : Tendsto (fun k : ℕ => (k/d-3)^2) atTop atTop := by
    apply tendsto_atTop_mono _ top
    intro k
    exact Nat.le_self_pow (by decide) _
  have q : Tendsto (fun k : ℕ => ((k/d:ℕ):ℝ)/k) atTop (𝓝 (1/(d:ℝ))) := by
    have h := (tendsto_nat_floor_mul_div_atTop (show 0≤1/(d:ℝ) by positivity)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
    apply h.congr'
    apply Eventually.of_forall
    intro k
    change (⌊(1/(d:ℝ))*k⌋₊:ℝ)/k = _
    rw [one_div,inv_mul_eq_div,Nat.floor_div_eq_div]
  have adjust := q.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
    Tendsto (fun k : ℕ => (3:ℝ)/k) atTop (𝓝 0))
  have norm : Tendsto (fun k : ℕ => ((k/d-3:ℕ):ℝ)/k) atTop (𝓝 (1/(d:ℝ))) := by
    rw [sub_zero] at adjust
    apply adjust.congr'
    filter_upwards [eventually_ge_atTop (3*d)] with k hk
    have hd := (Nat.le_div_iff_mul_le dp).mpr hk
    rw [Nat.cast_sub hd,Nat.cast_ofNat,sub_div]
  have res := (law.comp squares).mul (norm.pow 2)
  convert res.congr' ?_ using 1
  · ring
  filter_upwards [top.eventually_gt_atTop 0] with k pos
  have ne : (((k/d-3:ℕ):ℝ))≠0 := by exact_mod_cast pos.ne'
  change mass ((k/d-3)^2)/(((k/d-3)^2:ℕ):ℝ)*(((k/d-3:ℕ):ℝ)/k)^2 = _
  push_cast
  field_simp

private theorem finite_height (law : MassLaw) (J : ℕ) {c : ℝ}
    (hc : 3*c < ∑ j ∈ range J, (1/2:ℝ)/((j:ℝ)+1)^2) :
    ∀ᶠ n : ℕ in atTop, ∀ s : Fin n → ℕ+, IsEulerHyperBrick n s → c*(n:ℝ)^3 < logProduct s := by
  have lim := tendsto_finsetSum (range J) (fun j _ => scaled_mass law (j+1) (by omega))
  simp only [Nat.cast_add_one] at lim
  have lim' : Tendsto (fun n : ℕ => (∑ j ∈ range J, mass ((n/(j+1)-3)^2))/(n:ℝ)^2)
      atTop (𝓝 (∑ j ∈ range J, (1/2:ℝ)/((j:ℝ)+1)^2)) := by
    simpa only [sum_div] using lim
  filter_upwards [prefix_lower lim' hc] with n hn s brick
  exact hn.trans_le (integrated_budget brick J)

theorem cubic_height_of_mass (law : MassLaw) {c : ℝ} (hc : c < π^2/36) :
    ∀ᶠ n : ℕ in atTop, ∀ s : Fin n → ℕ+, IsEulerHyperBrick n s → c*(n:ℝ)^3 < logProduct s := by
  have z := (hasSum_nat_add_iff' 1).mpr (show HasSum (fun k : ℕ => (1:ℝ)/(k:ℝ)^2) (π^2/6) from hasSum_zeta_two)
  have h := (z.mul_left (1/2:ℝ)).tendsto_sum_nat
  have limit : Tendsto (fun J => ∑ j ∈ range J, (1/2:ℝ)/((j:ℝ)+1)^2) atTop (𝓝 (π^2/12)) := by
    convert h using 1 <;> simp <;> ring
  obtain ⟨J,hJ⟩ := (limit.eventually_const_lt (show 3*c < π^2/12 by linarith only [hc])).exists
  exact finite_height law J hJ

theorem side_height_of_mass (law : MassLaw) {c : ℝ} (hc : c < π^2/36) :
    ∀ᶠ n : ℕ in atTop, ∀ s : Fin n → ℕ+, IsEulerHyperBrick n s →
      ∃ i, exp (c*(n:ℝ)^2) < (s i:ℕ) := by
  filter_upwards [cubic_height_of_mass law hc] with n hn s brick
  by_contra! small
  have le : logProduct s ≤ ∑ _ : Fin n, c*(n:ℝ)^2 := by
    apply sum_le_sum
    intro i _
    exact (log_le_iff_le_exp (by exact_mod_cast (s i).2)).mpr (small i)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at le
  nlinarith only [hn s brick,le]

#print axioms EulerBrick.Height.cubic_height_of_mass
#print axioms EulerBrick.Height.side_height_of_mass
end EulerBrick.Height
