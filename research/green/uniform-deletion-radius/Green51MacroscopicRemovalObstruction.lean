import Green51HereditaryEditRadius

/-! # Proportional deletion budgets fail with probability tending to one -/

open scoped Pointwise

open Finset Filter Topology Real Green53BasisHoles Green51UniformSliceSpectrum Green51RootedSumsetInfluence Green51SlicePoissonHistogram
namespace Green51HereditaryEditRadius
open scoped Classical Pointwise

theorem proportional_failure (d s H : ℕ→ℕ) (gd : Tendsto d atTop atTop) (gs : Tendsto s atTop atTop)
    {lam θ : ℝ} (lp : 0<lam) (tp : 0<θ)
    (mass : Tendsto (fun i => (s i:ℝ)^2/(2*(2:ℝ)^(d i))) atTop (𝓝 lam))
    (budget : ∀ᶠ i in atTop, θ≤(H i:ℝ)/s i) :
    ∃ ε : ℝ, 0<ε ∧ Tendsto (fun i => ((deletion_failures (d i) (s i) (H i) lam ε).card:ℝ)/
      ((2^(d i)).choose (s i):ℝ)) atTop (𝓝 1) := by
  obtain ⟨ρ,rp,rs,rt,neq⟩ := nontangent lp tp
  let t (i : ℕ) := retained ρ (s i)
  let mu := lam*(1-ρ)^2
  let q := 2*lam*ρ
  let gap := |exp (-mu)-exp (-lam)-q*exp (-lam)|
  have gp : 0<gap := by
    apply abs_pos.mpr
    intro h
    exact neq (by dsimp [q,mu] at h;linarith)
  have qp : 0<q := by dsimp [q];positivity
  let ε := gap/(2*(2+q))
  have ep : 0<ε := by dsimp [ε];positivity
  have sep : ε+ε+ε*q<gap := by
    have e : ε*(2+q)=gap/2 := by dsimp [ε];field_simp
    linarith
  refine ⟨ε,ep,?_⟩
  let Q (i : ℕ) : ℝ := ((s i-t i:ℕ):ℝ)*s i/(2:ℝ)^(d i)
  have lim : Tendsto Q atTop (𝓝 q) := discarded_scale d s gs rp.le rs.le mass
  have left := (tendsto_const_nhds (x:=ε+ε)).add (lim.const_mul ε)
  have right := ((tendsto_const_nhds (x:=exp (-mu)-exp (-lam))).sub (lim.mul_const (exp (-lam)))).abs
  have beyond := left.eventually_lt right sep
  obtain ⟨K,par⟩ := critical_room d s gd lp mass
  have room : ∀ᶠ i in atTop,s i≤2^(d i) := par.mono fun _ h => h.2.2.1
  have sm (i : ℕ) : t i≤ s i := retained_le rp.le _
  have r2 : ∀ᶠ i in atTop,t i≤2^(d i) := room.mono fun i h => (sm i).trans h
  have a := sumset_density d s gd gs room lp.le mass ep
  have b := sumset_density d t gd (retained_growth s gs rs) r2 (show 0≤ mu by dsimp [mu];positivity)
    (retained_mass d s gs rs.le mass) ep
  have cut := removed_ratio s gs rp.le rs.le
  have lower := (tendsto_const_nhds (x:=(1:ℝ))).sub (a.add b)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using lower) tendsto_const_nhds
  · filter_upwards [room,budget,cut.eventually_lt_const rt,beyond,(tendsto_atTop.mp gs) 1] with i rn hi rh fail sp
    have hw : s i-t i ≤ H i := by
      have sp' : (0:ℝ)< s i := by exact_mod_cast (show 0< s i by omega)
      exact_mod_cast (div_le_div_iff_of_pos_right sp').mp (le_trans rh.le hi)
    have massbound := mt (normalized_test (lam:=lam) (mu:=mu) (ε:=ε) (sm i) rn hw) (not_le.mpr fail)
    linarith only [not_lt.mp massbound]
  · filter_upwards [room] with i rn
    apply (div_le_one (by exact_mod_cast Nat.choose_pos rn)).mpr
    have count := card_le_card (filter_subset (fun A : Finset (Cube (d i)) => ∃ B⊆A,
      (A\B).card≤H i ∧ ε*(A\B).card*s i < deletion_deviation A B (exp (-lam))) (slice (d i) (s i)))
    have size : (slice (d i) (s i)).card=(2^(d i)).choose (s i) := by simp [Green51UniformSliceSpectrum.slice,Cube,Fintype.card_pi]
    rw [size] at count
    exact_mod_cast count

end Green51HereditaryEditRadius

#print axioms Green51HereditaryEditRadius.proportional_failure
