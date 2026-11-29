import Erdos478CriticalMaximalMean

/-! From a small ordinary prime mean to a single density-one set with vanishing error. -/
namespace Erdos478.MaximalWindows
open Finset Real Filter Topology PrimeSpacing
open scoped Classical
noncomputable section

theorem primeMean_le_one {X : ℕ} {f : ℕ→ℝ} (cap : ∀ p∈Nat.primesLE X,f p≤1) : primeMean X f≤1 := by
  have bound := sum_le_sum cap
  simp only [sum_const,Nat.primesLE_card_eq_primeCounting,nsmul_eq_mul,mul_one] at bound
  unfold primeMean
  by_cases zero : X.primeCounting=0
  · simp [zero]
  · exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero zero))).mpr bound

theorem prime_markov (X : ℕ) (f : ℕ→ℝ) (pos : ∀ p∈Nat.primesLE X,0≤f p) {e : ℝ} (ep : 0<e)
    (P : ℕ→Prop) (bad : ∀ p∈Nat.primesLE X,P p → e≤f p) :
    primeFraction X P≤primeMean X f/e := by
  let S := (Nat.primesLE X).filter P
  have b := sum_le_sum (s:=S) (fun p hp => bad p (mem_filter.mp hp).1 (mem_filter.mp hp).2)
  have t := b.trans (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun p hp _ => pos p hp))
  simp only [sum_const,nsmul_eq_mul] at t
  apply (le_div_iff₀ ep).mpr
  change (S.card:ℝ)/X.primeCounting*e≤(∑ p∈Nat.primesLE X,f p)/X.primeCounting
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right t (Nat.cast_nonneg _)

private def tail (m : ℕ→ℝ) (X : ℕ) := m '' Set.Ici X

private theorem bounded_tail {m : ℕ→ℝ} (cap : ∀ n,m n≤1) (X : ℕ) : BddAbove (tail m X) :=
  ⟨1,fun _ hy => by obtain ⟨n,_,rfl⟩ := hy;exact cap n⟩

def tolerance (m : ℕ→ℝ) (X : ℕ) := sqrt (sSup (tail m X)+1/((X:ℝ)+1))

private theorem tail_self {m : ℕ→ℝ} (cap : ∀ n,m n≤1) (X : ℕ) : m X≤sSup (tail m X) :=
  le_csSup (bounded_tail cap X) ⟨X,Set.mem_Ici.mpr le_rfl,rfl⟩

theorem tolerance_properties {m : ℕ→ℝ} (nz : ∀ n,0≤m n) (cap : ∀ n,m n≤1)
    (dec : Tendsto m atTop (𝓝 0)) :
    Antitone (tolerance m) ∧ (∀ X,0<tolerance m X ∧ m X≤(tolerance m X)^2) ∧
    Tendsto (tolerance m) atTop (𝓝 0) := by
  have pos (X : ℕ) : 0≤sSup (tail m X) := (nz X).trans (tail_self cap X)
  have hm (X : ℕ) : 0<sSup (tail m X)+1/((X:ℝ)+1) := add_pos_of_nonneg_of_pos (pos X) (by positivity)
  have nonempty (X : ℕ) : (tail m X).Nonempty := ⟨m X,X,Set.mem_Ici.mpr le_rfl,rfl⟩
  refine ⟨?_,?_,?_⟩
  · intro X Y le
    apply sqrt_le_sqrt
    have sub : tail m Y⊆tail m X := Set.image_mono (Set.Ici_subset_Ici.mpr le)
    exact add_le_add (csSup_le_csSup (bounded_tail cap X) (nonempty Y) sub)
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ le))
  · intro X
    refine ⟨sqrt_pos.mpr (hm X),?_⟩
    rw [tolerance,sq_sqrt (hm X).le]
    exact (tail_self cap X).trans (le_add_of_nonneg_right (by positivity))
  · have tailLim : Tendsto (fun X => sSup (tail m X)) atTop (𝓝 0) := by
      apply Metric.tendsto_nhds.mpr
      intro ε ep
      obtain ⟨N,hit⟩ := eventually_atTop.mp (dec.eventually_lt_const (half_pos ep))
      filter_upwards [eventually_ge_atTop N] with X hx
      rw [Real.dist_eq,sub_zero,abs_of_nonneg (pos X)]
      apply lt_of_le_of_lt _ (half_lt_self ep)
      apply csSup_le (nonempty X)
      rintro y ⟨Y,hY,rfl⟩
      exact (hit Y (hx.trans hY)).le
    have sump : Tendsto (fun X : ℕ => 1/((X:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x:=(1:ℝ))))
    change Tendsto (fun n : ℕ => sqrt (sSup (tail m n)+1/((n:ℝ)+1))) atTop (𝓝 0)
    simpa only [Function.comp_def,add_zero,sqrt_zero] using
      (continuous_sqrt.continuousAt.tendsto.comp (tailLim.add sump))

theorem ordinary_good_set (f : ℕ→ℝ) (pos : ∀ p,0≤f p) (unit : ∀ p,f p≤1)
    (dec : Tendsto (fun X => primeMean X f) atTop (𝓝 0)) :
    ∃ τ : ℕ→ℝ,Antitone τ ∧ (∀ X,0<τ X) ∧ Tendsto τ atTop (𝓝 0) ∧
      Tendsto (fun X => primeFraction X (fun p => f p≤τ p)) atTop (𝓝 1) := by
  let m (X : ℕ) := primeMean X f
  obtain ⟨anti,props,lim⟩ := tolerance_properties (m:=m)
    (fun _ => mean_nonneg (fun p _ => pos p)) (fun _ => primeMean_le_one (fun p _ => unit p)) dec
  let τ := tolerance m
  have low (X) := (props X).1
  have rare : Tendsto (fun X => primeFraction X (fun p => ¬f p≤τ p)) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => by unfold primeFraction;positivity) _ lim
    intro X
    have mark := prime_markov X f (fun p _ => pos p) (low X) (fun p => ¬f p≤τ p)
      (fun p hp bad => (anti (Nat.mem_primesLE.mp hp).1).trans (le_of_not_ge bad))
    apply mark.trans ((div_le_iff₀ (low X)).mpr ?_)
    simpa only [sq] using (props X).2
  refine ⟨τ,anti,low,lim,?_⟩
  have comp := fraction_complement (fun p => f p≤τ p)
  apply (show Tendsto (fun X => 1-primeFraction X (fun p => ¬f p≤τ p)) atTop (𝓝 1) by
    simpa using tendsto_const_nhds.sub rare).congr'
  filter_upwards [comp] with X h
  linarith only [h]

#print axioms primeMean_le_one
#print axioms prime_markov
#print axioms tolerance
#print axioms tolerance_properties
#print axioms ordinary_good_set
end
end Erdos478.MaximalWindows