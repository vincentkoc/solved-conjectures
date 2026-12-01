import Green49ConditionalShellTails
import Green49TiltedShellDecay

/-! # The exact optimizer on linear-sized coordinate blocks -/

open Filter Finset Real
open scoped Topology Classical Pointwise
namespace Green49BallShellConcentration

open Green49BallCoordinateSections Green49BallWeightProfile Green49PartialCosetMaximum
open Green49OutsideShellProfile Green49BinomialModeBounds Green49EntropyVolumeLimits
open Green49TiltedShellDecay Green49ConditionalShellTails

/-- The optimal proportion at a dimension budget and a translate budget. -/
noncomputable def fraction (n d r m : ℕ) := (profile d (n-d) r m:ℝ)/(volume n r)

theorem fraction_le_one {n d : ℕ} (hd : d≤n) (r m : ℕ) : fraction n d r m ≤ 1 := by
  obtain ⟨W,T,_,_,eq⟩ := attain hd m
  have bound := card_le_card (filter_subset (fun x => x ∈ (T : Set (𝔽₂ n)) + W) (ball n r))
  change hits W T r ≤ (ball n r).card at bound
  rw [eq r, ball_count] at bound
  exact (div_le_one (by exact_mod_cast volume_pos n r : (0:ℝ)<volume n r)).mpr
    (by exact_mod_cast bound)

theorem fraction_mono (n d r : ℕ) : Monotone (fraction n d r) := by
  intro a b le
  exact div_le_div_of_nonneg_right (by exact_mod_cast profile_monotone d (n-d) r le)
    (Nat.cast_nonneg _)

theorem eventually_fit (R : ℕ → ℕ) {p : ℝ} (pp : 0<p) (ph : p<1/2)
    (radius : Tendsto (fun n => (R n:ℝ)/n) atTop (𝓝 p)) :
    ∀ᶠ n in atTop, 0<R n ∧ 2*R n ≤ n := by
  filter_upwards [eventually_gt_atTop (0:ℕ),radius.eventually (lt_mem_nhds pp),
    radius.eventually (gt_mem_nhds ph)] with n hn hp hq
  have np : (0:ℝ)<n := by exact_mod_cast hn
  have pos := (div_pos_iff_of_pos_right np).mp hp
  have small := (div_lt_iff₀ np).mp hq
  exact ⟨by exact_mod_cast pos, by exact_mod_cast (show (2:ℝ)*R n ≤ n by linarith)⟩

/-- At complete outside shells, coverage tends to zero below and to one above the density. -/
theorem shell_law (R D S : ℕ → ℕ) {p q β : ℝ} (pp : 0<p) (ph : p<1/2)
    (qp : 0<q) (q1 : q<1) (bp : 0<β) (fit : ∀ n, D n ≤ n)
    (radius : Tendsto (fun n => (R n:ℝ)/n) atTop (𝓝 p))
    (block : Tendsto (fun n => ((n-D n:ℕ):ℝ)/n) atTop (𝓝 β))
    (cut : Tendsto (fun n => (S n:ℝ)/n) atTop (𝓝 (β*q))) :
    let f := fun n => fraction n (D n) (R n) (volume (n-D n) (S n))
    (q<p → Tendsto f atTop (𝓝 0)) ∧ (p<q → Tendsto f atTop (𝓝 1)) := by
  have p1 : p<1 := by linarith
  have pick (n : ℕ) : ∃ J : Finset (Fin n), J.card=D n := by
    obtain ⟨J,_,h⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (by simpa using fit n)
    exact ⟨J,h⟩
  choose J hj using pick
  let v := tilt p q
  let tail (n : ℕ) := ((n+1:ℕ):ℝ)*(1-(R n:ℝ)/n+((R n:ℝ)/n)*v)^(n-D n)/v^(S n)
  let lo (n : ℕ) := ((lowerSet (J n) (R n) (S n)).card:ℝ)/volume n (R n)
  let hi (n : ℕ) := ((upperSet (J n) (R n) (S n)).card:ℝ)/volume n (R n)
  have low_eq (n : ℕ) : lo n = fraction n (D n) (R n) (volume (n-D n) (S n)) := by
    simp only [lo,complete_shell,hj,fraction]
  have total (n : ℕ) : lo n + hi n = 1 := by
    have eq := split_counts (J n) (R n) (S n)
    have vp : (volume n (R n):ℝ)≠0 := by exact_mod_cast (volume_pos n (R n)).ne'
    dsimp [lo,hi]
    rw [←add_div, ←Nat.cast_add, eq, div_self vp]
  constructor
  · intro lt
    have small : Tendsto tail atTop (𝓝 0) := decay R _ S pp p1 qp q1 lt.ne' bp radius block cut
    apply (squeeze_zero' (Eventually.of_forall (fun n => show 0≤lo n by dsimp [lo]; positivity)) _ small).congr low_eq
    filter_upwards [eventually_fit R pp ph radius] with n hn
    have h := (tails hn.1 hn.2 (J n) (S n) (tilt_pos pp p1 qp q1)).1
      ((tilt_le_one_iff pp q1).mpr lt.le)
    simpa only [lo,tail,hj,v] using h
  · intro lt
    have small : Tendsto tail atTop (𝓝 0) := decay R _ S pp p1 qp q1 lt.ne bp radius block cut
    have van : Tendsto hi atTop (𝓝 0) := by
      apply squeeze_zero' (Eventually.of_forall (fun n => show 0≤hi n by dsimp [hi]; positivity)) _ small
      filter_upwards [eventually_fit R pp ph radius] with n hn
      have h := (tails hn.1 hn.2 (J n) (S n) (tilt_pos pp p1 qp q1)).2
        ((one_le_tilt_iff pp q1).mpr lt.le)
      simpa only [hi,tail,hj,v] using h
    have result : Tendsto (fun n => 1-hi n) atTop (𝓝 (1:ℝ)) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub van
    exact result.congr (fun n => (by linarith only [total n] : 1-hi n=lo n).trans (low_eq n))

end Green49BallShellConcentration

#print axioms Green49BallShellConcentration.fraction_le_one
#print axioms Green49BallShellConcentration.shell_law
