import Green51OneHolePopulation
import Green51SupercriticalAffineSumsets
import Green51ConditionalRootOrbitRate

/-! # Sharp decay of nonprimitive roots throughout the supercritical fixed-size regime -/

open scoped Pointwise

namespace Green51RootScarcity
open Green51OneHoleRoots Green51ExceptionalRoots Green51BoundaryPairs Green51SliceThreshold
open Green51HyperplaneAsymptotic Filter Real
open scoped Topology

theorem outside_grows (k : ℕ→ℕ) {ε : ℝ} (pos : 0<ε)
    (sizes : ∀ᶠ n in atTop, 16*(1+ε)*(scale n:ℝ)*Real.log (8*scale n)≤(k n:ℝ)^2) :
    Tendsto k atTop atTop := by
  have grow : Tendsto scale atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1<(2:ℕ))
  have logs := Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop.comp grow).const_mul_atTop
    (by norm_num : (0:ℝ)<8))
  apply tendsto_atTop.mpr
  intro t
  filter_upwards [grow.eventually_ge_atTop (t^2+1),logs.eventually_ge_atTop 1,sizes] with n hn hl hs
  have logarithm : 1≤ Real.log (8*(scale n:ℝ)) := hl
  have sn : 0≤(scale n:ℝ) := Nat.cast_nonneg _
  have bound : (scale n:ℝ)≤(k n:ℝ)^2 := by
    apply le_trans _ hs
    calc
      _ = 1*(scale n:ℝ)*1 := by ring
      _ ≤ 16*(1+ε)*(scale n:ℝ)*Real.log (8*scale n) := by
        gcongr <;> linarith
  have nn : t^2+1≤(k n)^2 := by
    have bb : scale n≤(k n)^2 := by exact_mod_cast bound
    omega
  by_contra! lt
  have := Nat.pow_le_pow_left lt.le 2
  omega

theorem supercritical_roots (k : ℕ→ℕ) {ε c : ℝ} (pos : 0<ε) (rate : c< Real.log 2/4)
    (sizes : ∀ᶠ n in atTop, 0< k n ∧ k n≤4*scale n ∧
      16*(1+ε)*(scale n:ℝ)*Real.log (8*scale n)≤(k n:ℝ)^2) : ∀ᶠ n in atTop,
    ((irregularRows (Half n) (k n)).card:ℝ)/(uniqueRows (Half n) (k n)).card≤ Real.exp (-c*k n) := by
  have valid := sizes.mono (fun _ h => And.intro h.1 h.2.1)
  have growth := outside_grows k pos (sizes.mono (fun _ h => h.2.2))
  exact conditional_discount k growth (valid.mono (fun _ h => h.2)) (unique_limit k valid (logarithmic_window k pos sizes)) rate

theorem sharp_half {c : ℝ} (rate : Real.log 2/4< c) : ∀ᶠ n in atTop,
    Real.exp (-c*(4*scale n)) < (dense_count n:ℝ)/(uniqueRows (Half n) (4*scale n)).card := by
  have lb := conditional_rate.eventually_const_lt (show -c/2 < -Real.log 2/8 by linarith)
  filter_upwards [lb,eventually_ge_atTop 8] with n hn large
  have mp : 0<(scale n:ℝ) := by exact_mod_cast (show 0< scale n by unfold scale; positivity)
  have hp : 0<(8:ℝ)*scale n := by positivity
  have h := (lt_div_iff₀ hp).mp hn
  have lo := lower_of_dimension (V:=Half n) (by simp [Half]) large
  have p : 0< dense_count n := by
    change 0<(irregularRows (Half n) (4*2^n)).card
    have := pow_pos (by decide : 0<(8:ℕ)) (2^n)
    omega
  have sub : dense_count n≤(uniqueRows (Half n) (4*scale n)).card := Finset.card_le_card (Finset.filter_subset _ _)
  have pu := p.trans_le sub
  have lr := Real.exp_lt_exp.mpr h
  rw [Real.exp_log (div_pos (Nat.cast_pos.mpr p) (Nat.cast_pos.mpr pu))] at lr
  exact (show -c*(4*(scale n:ℝ))=(-c/2)*(8*scale n) by ring) ▸ lr

end Green51RootScarcity

#print axioms Green51RootScarcity.outside_grows
#print axioms Green51RootScarcity.supercritical_roots
#print axioms Green51RootScarcity.sharp_half
