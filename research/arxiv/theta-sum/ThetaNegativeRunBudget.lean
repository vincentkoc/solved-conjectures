import ThetaNegativeRunCRT
import ThetaPrimeDensity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Size and cost of the prime pool used to construct negative runs. -/
namespace Arxiv.«2501.03234».ThetaNegativeRunBudget
open Filter Finset Real ThetaNegativeRunCRT
open scoped Topology
noncomputable section

def L (X : ℕ) := log X
def T (X : ℕ) := log (L X)
def length (c : ℝ) (X : ℕ) := ⌊c*L X/(T X)^2⌋₊
def digits (K : ℝ) (X : ℕ) := ⌈K*T X⌉₊
def ceiling (D : ℝ) (X : ℕ) := ⌈D*L X⌉₊

theorem L_top : Tendsto L atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
theorem T_top : Tendsto T atTop atTop := tendsto_log_atTop.comp L_top

theorem pool_loss (P Y : ℕ) : Y.primeCounting≤(pool P Y).card+P := by
  classical
  rw [←Nat.primesLE_card_eq_primeCounting]
  let a := (Nat.primesLE Y).filter (fun p => ¬P≤p)
  have he : (pool P Y).card+a.card=(Nat.primesLE Y).card := by apply card_filter_add_card_filter_not
  have hs : a⊆range P := fun p hp => mem_range.mpr (lt_of_not_ge (mem_filter.mp hp).2)
  have hh := card_le_card hs
  rw [card_range] at hh;omega

theorem capacity {g b : ℝ} (hg : 0<g) (hb : 1<b) (P : ℕ) :
    ∃ D : ℝ,0<D ∧ ∀ᶠ X : ℕ in atTop,
      0<ceiling D X ∧ ∀ t : ℕ,(t:ℝ)*T X≤g*L X →
        t≤(pool P (ceiling D X)).card ∧ (t:ℝ)*log (ceiling D X)≤(g*b)*L X := by
  let a := log 2/2
  have ha : 0<a := by dsimp [a];positivity
  let D := b*(g+1)/a
  have hb' : 0<b := by linarith
  have hD : 0<D := by dsimp [D];positivity
  have hDe : a*D=b*(g+1) := by dsimp [D];field_simp
  have hY : Tendsto (ceiling D) atTop atTop := tendsto_nat_ceil_atTop.comp (L_top.const_mul_atTop hD)
  have hsmall := L_top.eventually (isLittleO_log_id_atTop.bound (show 0<1/((P:ℝ)+1) by positivity))
  refine ⟨D,hD,?_⟩
  filter_upwards [L_top.eventually_ge_atTop 1,T_top.eventually_ge_atTop 1,
    T_top.eventually_ge_atTop (log (D+1)/(b-1)),
    hY.eventually ThetaPrimeDensity.prime_count_lower,hY.eventually_gt_atTop 0,hsmall] with X hx ht hy hp hpos hrat
  let Y := ceiling D X
  have hl : 0<L X := by linarith
  have ht' : 0<T X := by linarith
  have lo : D*L X≤(Y:ℝ) := Nat.le_ceil _
  have hi : (Y:ℝ)≤(D+1)*L X := by
    have HH : (Y:ℝ)<D*L X+1 := Nat.ceil_lt_add_one (by positivity)
    nlinarith only [HH,hx]
  have hlog : log Y≤b*T X := by
    have H := log_le_log (by exact_mod_cast hpos : 0<(Y:ℝ)) hi
    rw [log_mul (by positivity) hl.ne'] at H
    have hh := (div_le_iff₀ (by linarith : 0<b-1)).mp hy
    change log Y≤log (D+1)+T X at H
    linarith
  have hrat' : (P:ℝ)*T X≤L X := by
    change ‖log (L X)‖≤1/((P:ℝ)+1)*‖L X‖ at hrat
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by exact ht'.le),abs_of_pos hl,one_div,inv_mul_eq_div] at hrat
    have h' := (le_div_iff₀ (by positivity : 0<(P:ℝ)+1)).mp hrat
    change T X*((P:ℝ)+1)≤L X at h'
    nlinarith only [h',ht']
  have lc : ((pool P Y).card:ℝ)*T X≥g*L X := by
    have h₁ := mul_le_mul_of_nonneg_left lo ha.le
    change a*(Y:ℝ)≤Y.primeCounting*log Y at hp
    have h₂ := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α:=ℝ) Y.primeCounting)
    have h₃ : (Y.primeCounting:ℝ)≤(pool P Y).card+(P:ℝ) := by exact_mod_cast pool_loss P Y
    have h₄ := mul_le_mul_of_nonneg_right h₃ (mul_nonneg hb'.le ht'.le)
    have h₅ := mul_le_mul_of_nonneg_left hrat' hb'.le
    rw [←mul_assoc,hDe] at h₁
    apply le_of_mul_le_mul_left (a:=b)
    · linarith only [h₁,hp,h₂,h₄,h₅]
    · exact hb'
  refine ⟨hpos,fun t hrk => ⟨?_,?_⟩⟩
  · exact_mod_cast le_of_mul_le_mul_right (hrk.trans lc) ht'
  · have h₁ := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α:=ℝ) t)
    have h₂ := mul_le_mul_of_nonneg_left hrk hb'.le
    linarith only [h₁,h₂]

theorem bounds {c K U b : ℝ} (hc : 0<c) (hK : 0<K) (hU : K<U) (hb : 1<b) (P : ℕ) :
    ∃ D : ℝ,0<D ∧ ∀ᶠ X : ℕ in atTop,
      length c X*digits K X≤(pool P (ceiling D X)).card ∧ 0<ceiling D X ∧
      ((length c X*digits K X:ℕ):ℝ)*log (ceiling D X)≤(c*U*b)*L X := by
  obtain ⟨D,hD,B⟩ := capacity (mul_pos hc (hK.trans hU)) hb P
  refine ⟨D,hD,?_⟩
  filter_upwards [B,L_top.eventually_gt_atTop 0,T_top.eventually_gt_atTop 0,
    T_top.eventually_ge_atTop (1/(U-K))] with X hB hl ht' hk
  let r := length c X
  let k := digits K X
  have hr : (r:ℝ)≤c*L X/(T X)^2 := Nat.floor_le (by positivity)
  have hkl : (k:ℝ)≤U*T X := by
    have h₁ : (k:ℝ)<K*T X+1 := Nat.ceil_lt_add_one (by positivity)
    have hh := (div_le_iff₀ (sub_pos.mpr hU)).mp hk
    linarith
  have hrk : (r*k:ℝ)*T X≤c*U*L X := by
    have hh := mul_le_mul hr hkl (Nat.cast_nonneg _) (by positivity)
    have he : c*L X/(T X)^2*(U*T X)=(c*U*L X)/T X := by field_simp
    exact (le_div_iff₀ ht').mp (he ▸ hh)
  have hh := hB.2 (r*k) (by simpa only [Nat.cast_mul] using hrk)
  exact ⟨hh.1,hB.1,hh.2⟩

#print axioms capacity
#print axioms bounds
end
end Arxiv.«2501.03234».ThetaNegativeRunBudget
