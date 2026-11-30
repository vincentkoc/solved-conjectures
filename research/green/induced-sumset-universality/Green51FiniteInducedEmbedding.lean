import Green51InducedSumsetUniversality

/-! # A finite exceptional probability bound for induced universality -/

open scoped Pointwise

open Finset Real Filter Topology Green53BasisHoles Green51PoissonCayleyMixing Green51SlicePoissonHistogram
namespace Green51InducedSumsetUniversality
open scoped Classical Pointwise
local notation "Ω" => Green51UniformSliceSpectrum.slice

noncomputable def universal_failures (n s m : ℕ) : Finset (Finset (Cube n)) :=
  (Ω n s).filter fun A => ¬is_universal A m

theorem finite_universal_bound {n s m : ℕ} (dim : 2≤n) (sz : 2≤ s) (room : s≤2^n)
    {K δ β γ η : ℝ} (kp : 0<K) (dp : 0<δ) (cap : δ≤4*K) (floor : 1≤δ*(2:ℝ)^n)
    (budget : (s:ℝ)^2≤K*(2:ℝ)^n) (bp : 0<β) (bu : β≤1) (hp : 0<η)
    (lo : γ+η≤1-miss_fraction n s) (hi : γ+η≤ miss_fraction n s)
    (growth : 1≤(γ-β)*((2:ℝ)^n*β^m)) (fit : (m:ℝ)*(2*δ)^2<η^2*(β^m)^2) :
    ((universal_failures n s m).card:ℝ)/((2^n).choose s:ℝ)≤
      2*(2:ℝ)^n*exp (-(δ^2/(16*K))*((2:ℝ)^n/s)) := by
  let N := (2:ℝ)^n
  have sub : universal_failures n s m⊆menu_failures n s 1 (δ*N) := by
    intro A ha
    obtain ⟨mem,fail⟩ := mem_filter.mp ha
    by_contra out
    apply fail
    apply universal_from_spectrum A bp bu hp lo (by linarith only [hi]) growth (B:=2*δ*N) ?_
      (finite_spectrum dim sz floor A mem out)
    have h := mul_lt_mul_of_pos_right fit (show 0<N^2 by dsimp [N];positivity)
    dsimp [N] at h ⊢
    linarith only [h]
  let a := δ/(4*K)
  have pos : 0<a := by dsimp [a];positivity
  have top : a≤1 := (div_le_one (by positivity)).mpr cap
  have small : 4*a*K≤δ := by dsimp [a];field_simp;linarith
  have start := menu_bound room (by omega) (m:=1) dp pos top small budget
  have eq : a*δ/4=δ^2/(16*K) := by dsimp [a];field_simp;ring
  rw [eq] at start
  apply (div_le_div_of_nonneg_right (show ((universal_failures n s m).card:ℝ)≤
    (menu_failures n s 1 (δ*N)).card by exact_mod_cast card_le_card sub) (by positivity)).trans
  simpa only [Nat.cast_one,mul_one,mul_left_comm,mul_assoc] using start

theorem missing_limit (d s : ℕ→ℕ) (gd : Tendsto d atTop atTop) (gs : Tendsto s atTop atTop)
    (room : ∀ᶠ k in atTop,s k≤2^(d k)) {lam : ℝ}
    (mass : Tendsto (fun k => (s k:ℝ)^2/(2*(2:ℝ)^(d k))) atTop (𝓝 lam)) :
    Tendsto (fun k => miss_fraction (d k) (s k)) atTop (𝓝 (exp (-lam))) := by
  let a (k : ℕ) := direction_tag (d k)
  have live : ∀ᶠ k in atTop,s k≤2^(d k) ∧ a k≠0 := by
    filter_upwards [room,(tendsto_atTop.mp gd) 1] with k rs dim
    exact ⟨rs,tag_nonzero dim⟩
  have lim := direction_probability d s a gd gs live mass 0
  simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,one_mul] at lim
  apply lim.congr'
  filter_upwards [live,(tendsto_atTop.mp gs) 2] with k hk hs
  exact exact_missing _ hk.2 hs

end Green51InducedSumsetUniversality

#print axioms Green51InducedSumsetUniversality.universal_failures
#print axioms Green51InducedSumsetUniversality.finite_universal_bound
#print axioms Green51InducedSumsetUniversality.missing_limit
