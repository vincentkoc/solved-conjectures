import HosoyaPrimeApproximationGap

/-! The liminf is taken over all rational primes, allowing an infinite value. -/
namespace Arxiv.«2211.10788».PrimeApproximation
open Filter Real
open scoped Topology ENNReal

def along (S : Set ℕ) : Filter ℕ := atTop ⊓ 𝓟 S
def hits (b : Bool) : Set ℕ := {p | p.Prime ∧ diagonal b p}
noncomputable def primeLiminf (b : Bool) : ℝ≥0∞ :=
  liminf (fun p=>ENNReal.ofReal (score b p)) (along {p : ℕ | p.Prime})

theorem along_neBot {S : Set ℕ} (h : S.Infinite) : NeBot (along S) :=
  frequently_mem_iff_neBot.mp (Nat.frequently_atTop_iff_infinite.mpr h)

theorem lower_liminf (b : Bool) (c : ℝ) (h : ∀ᶠ p in along {p : ℕ | p.Prime},
    c-remainderBound p≤normalized b p) : ENNReal.ofReal (c/sqrt 5)≤primeLiminf b := by
  have : NeBot (along {p : ℕ | p.Prime}) := along_neBot Nat.infinite_setOfPred_prime
  have lim := remainder_tends_zero.mono_left (show along {p : ℕ | p.Prime}≤atTop from inf_le_left)
  have l : Tendsto (fun p=>(c-remainderBound p)/sqrt 5) (along {p : ℕ | p.Prime}) (𝓝 (c/sqrt 5)) := by
    simpa using ((tendsto_const_nhds (x:=c)).sub lim).div_const (sqrt 5)
  rw [←(ENNReal.tendsto_ofReal l).liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [h] with p hp
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ (by positivity : 0<sqrt 5)).mpr (by simpa [normalized,mul_comm] using hp))

theorem absolute_lower (b : Bool) : ENNReal.ofReal (1/sqrt 5)≤primeLiminf b := by
  apply lower_liminf
  apply eventually_inf_principal.mpr
  filter_upwards [eventually_ge_atTop 6] with p hp pr
  exact universal_bound b pr hp

theorem liminf_of_infinite (b : Bool) (infinity : (hits b).Infinite) :
    primeLiminf b=ENNReal.ofReal (1/sqrt 5) := by
  apply le_antisymm _ (absolute_lower b)
  have : NeBot (along (hits b)) := along_neBot infinity
  have lim:=remainder_tends_zero.mono_left (show along (hits b)≤atTop from inf_le_left)
  have l : Tendsto (fun p=>(1+remainderBound p)/sqrt 5) (along (hits b)) (𝓝 (1/sqrt 5)) := by
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).add lim).div_const (sqrt 5)
  rw [←(ENNReal.tendsto_ofReal l).liminf_eq]
  have sub : along (hits b)≤along {p : ℕ | p.Prime} :=
    inf_le_inf_left _ (Filter.principal_mono.mpr (fun p h=>h.1))
  apply (liminf_le_liminf_of_le (u:=fun p=>ENNReal.ofReal (score b p)) sub).trans
  refine liminf_le_liminf ?_
  apply eventually_inf_principal.mpr
  filter_upwards [eventually_ge_atTop 6] with p hp mem
  apply ENNReal.ofReal_le_ofReal
  apply (le_div_iff₀ (by positivity : 0<sqrt 5)).mpr
  have e:=le_of_abs_le (error_of_hit b hp mem.2)
  unfold normalized at e
  linarith

theorem gap_of_finite (b : Bool) (fin : (hits b).Finite) :
    ENNReal.ofReal (sqrt 5)≤primeLiminf b := by
  have eq : 5/sqrt 5=sqrt 5 := by
    apply (div_eq_iff (by positivity : sqrt 5≠0)).mpr
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤5)]
  rw [←eq]
  apply lower_liminf
  apply eventually_inf_principal.mpr
  have no : ∀ᶠ p : ℕ in atTop,p∉hits b := by
    rw [←Nat.cofinite_eq_atTop]
    exact fin.compl_mem_cofinite
  filter_upwards [eventually_ge_atTop 6,no] with p hp miss pr
  exact gap_of_miss b pr hp (fun d=>miss ⟨pr,d⟩)

#print axioms absolute_lower
#print axioms liminf_of_infinite
#print axioms gap_of_finite
end Arxiv.«2211.10788».PrimeApproximation
