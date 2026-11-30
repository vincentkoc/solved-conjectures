import Green39PrescribedCoverRates
import Green39AbelianCriticalBlocks
import Green39MinimumMixedCover

/-! # Sharp cost of fixing centres before sampling at any fixed confidence -/

open Real Finset Filter Topology Green39IndependentSliceProbability Green39PrimeAffineThreshold
open Green39TypicalDifferenceSet Green39PrescribedCoverRates Green39SharpAffineHoles Green39AdaptiveAffineHoles
open scoped Pointwise Classical

namespace Green39FixedConfidenceThreshold

variable (G : Type*) [Fintype G] [AddCommGroup G]

def feasible (k m : ℕ) (c : ℝ) : Prop :=
  ∃ T : Finset G, T.card ≤ m ∧ c ≤ chance (fun A => A+T=univ) k

noncomputable def minimum (k : ℕ) (c : ℝ) : ℕ :=
  if h : ∃ m, feasible G k m c then Nat.find h else 0

theorem bracket {c d b : ℝ} (cp : 0<c) (co : c<1) (dp : 0<d) (do' : d<1) (bo : 1<b) :
    ∀ᶠ k : ℕ in atTop, ∀ (G : Type*) [Fintype G] [AddCommGroup G], (Fintype.card G).sqrt=k →
      ⌊d*k*log k⌋₊ < minimum G k c ∧ minimum G k c ≤ ⌊b*k*log k⌋₊ := by
  let a := (1+b)/2
  have ap : 1<a := by dsimp [a];linarith
  have ab : a<b := by dsimp [a];linarith
  have top : Tendsto (fun k : ℕ => log (k:ℝ)) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have inv : Tendsto (fun k : ℕ => 1/(k:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have decay : Tendsto (fun k : ℕ => exp (-(a-1)*log k)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (top.const_mul_atTop_of_neg (by linarith only [ap]))
  have eps := decay.const_mul 4
  rw [mul_zero] at eps
  filter_upwards [subthreshold dp do',Green39AbelianCriticalBlocks.upper_rate ap ab,inv.eventually_lt_const cp,
    eps.eventually_lt_const (sub_pos.mpr co),eventually_ge_atTop (1:ℕ)] with k lo hi tiny gap pos
  intro H _ _ eq
  obtain ⟨T,U,ku,sz,pr⟩ := hi H eq
  have cap := (card_le_card_add_right (s:=T) (card_pos.mp (pos.trans ku))).trans sz
  have tot := complement_chance (G:=H) (k:=k) (eq ▸ Nat.sqrt_le_self _) (fun A => A+T=univ)
  have ok : c ≤ chance (fun A : Finset H => A+T=univ) k := by
    linarith only [tot,pr,gap]
  have high : feasible H k ⌊b*k*log k⌋₊ c := ⟨T,cap,ok⟩
  let ex : ∃ m, feasible H k m c := ⟨_,high⟩
  rw [minimum,dif_pos ex]
  refine ⟨?_,Nat.find_min' ex high⟩
  by_contra! bad
  obtain ⟨V,vc,yes⟩ := Nat.find_spec ex
  have fail := lo H eq V (vc.trans bad)
  linarith only [yes,fail,tiny]

theorem limit {ι : Type*} {F : Filter ι} (H : ι → Type*) [∀ i, Fintype (H i)] [∀ i, AddCommGroup (H i)]
    (grow : Tendsto (fun i => Fintype.card (H i)) F atTop) {c : ℝ} (cp : 0<c) (co : c<1) :
    Tendsto (fun i => let k := (Fintype.card (H i)).sqrt
      (minimum (H i) k c:ℝ)/(k*log k)) F (𝓝 1) := by
  have top := sqrt_top.comp grow
  have pos := top.eventually_ge_atTop (2:ℕ)
  apply tendsto_order.2
  constructor
  · intro l small
    let d := (max l 0+1)/2
    have dl : l<d := by dsimp [d];have := le_max_left l (0:ℝ);have := max_lt small zero_lt_one;linarith
    have dp : 0<d := by dsimp [d];have := le_max_right l (0:ℝ);linarith
    have one : d<1 := by dsimp [d];have := max_lt small zero_lt_one;linarith
    filter_upwards [top.eventually (bracket cp co dp one (by norm_num : (1:ℝ)<2)),pos] with i rate big
    let k := (Fintype.card (H i)).sqrt
    have kk : (1:ℝ)<k := by exact_mod_cast (show 1<k from big)
    have scale : 0<(k:ℝ)*log k := mul_pos (zero_lt_one.trans kk) (log_pos kk)
    have lower := (rate (H i) rfl).1
    have next : (⌊d*k*log k⌋₊:ℝ)+1 ≤ minimum (H i) k c := by exact_mod_cast lower
    apply (lt_div_iff₀ scale).mpr
    have cut := (Nat.lt_floor_add_one (d*k*log k)).trans_le next
    nlinarith only [cut,mul_lt_mul_of_pos_right dl scale]
  · intro h big
    let b := (1+h)/2
    have bo : 1<b := by dsimp [b];linarith
    have bh : b<h := by dsimp [b];linarith
    filter_upwards [top.eventually (bracket cp co (by norm_num : (0:ℝ)<1/2) (by norm_num) bo),pos] with i rate sz
    let k := (Fintype.card (H i)).sqrt
    have kk : (1:ℝ)<k := by exact_mod_cast (show 1<k from sz)
    have scale : 0<(k:ℝ)*log k := mul_pos (zero_lt_one.trans kk) (log_pos kk)
    have bound := (rate (H i) rfl).2
    have nb : 0≤b*(k:ℝ)*log k := by have := zero_lt_one.trans bo;have := log_pos kk;positivity
    have cut : (minimum (H i) k c:ℝ) ≤ b*k*log k := (Nat.cast_le.mpr bound).trans (Nat.floor_le nb)
    apply (div_lt_iff₀ scale).mpr
    nlinarith only [cut,mul_lt_mul_of_pos_right bh scale]

#print axioms bracket
#print axioms limit

end Green39FixedConfidenceThreshold
