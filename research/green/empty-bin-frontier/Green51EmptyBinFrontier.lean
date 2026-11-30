import Green51EmptyBinMenuUpper
import Green51EmptyBinRateSlope
import Green51EmptyBinRationalTypes
import Green51EmptyBinCoordinateFamilies

/-! # The sharp entropy threshold for leaving a prescribed fraction of the group uncovered -/

open scoped Pointwise

open Finset Set Real Filter Green51TypedCoordinateMenus Green51NearTilingMenus Green51OccupancyTypes
namespace Green51EmptyBinFrontier
open scoped Classical Pointwise Topology

/-- Matching families use actual coordinate subgroups and samples without replacement. -/
theorem attainment {t ε δ : ℝ} (tp : 0<t) (ep : 0<ε) (cut : share t≤δ) :
    ∃ (W : ℕ) (L : ℕ → ℕ),0<W ∧ (∀ n,3≤L n) ∧
      (∀ᶠ n : ℕ in atTop,log (1+(L n:ℝ))≤(cost t+ε)*(n*W:ℕ)) ∧
      Tendsto (fun n : ℕ => near_fraction (cyclic_menu (n*W) (L n)) (n*W) δ) atTop (𝓝 1) := by
  obtain ⟨d,w,wp,mean,few,cheap⟩ := near_optimal_type tp ep
  have rate := budget_entropy w wp
  refine ⟨total_mass w,fun n => budget w n n,wp,fun n => by change 3≤budget w n n;unfold budget;omega,?_,
    near_coordinates w wp mean (few.trans cut)⟩
  filter_upwards [rate.eventually_lt_const cheap,eventually_gt_atTop (0:ℕ)] with n hn np
  exact ((div_lt_iff₀ (show (0:ℝ)<(n*total_mass w:ℕ) by exact_mod_cast Nat.mul_pos np wp)).mp hn).le

/-- Every subtypical positive missing fraction has a unique tilt. Its rate excludes
smaller menus uniformly over finite groups, and cyclic products attain every larger rate. -/
theorem original {δ : ℝ} (dp : 0<δ) (du : δ<exp (-1)) :
    ∃ t∈Ioo (0:ℝ) 1,share t=δ ∧ (∀ u∈Ioo (0:ℝ) 1,share u=δ → u=t) ∧
      0<cost t ∧ cost t<1 ∧ ∀ ε : ℝ,0<ε →
      (∀ {G : ℕ → Type*} [∀ n,Fintype (G n)] [∀ n,DecidableEq (G n)] [∀ n,AddGroup (G n)]
        (a b : ℕ → ℕ) (menu : (n : ℕ) → Finset (Finset (G n))),
        Tendsto a atTop atTop → Tendsto b atTop atTop →
        (∀ᶠ n in atTop,Fintype.card (G n)=b n*a n) →
        (∀ᶠ n in atTop,∀ A∈menu n,A.card=a n) →
        (∀ᶠ n in atTop,log ((menu n).card+1:ℝ)≤(cost t-2*ε)*b n) →
        ∀ᶠ n in atTop,near_fraction (menu n) (b n) δ≤exp (-ε*b n)) ∧
      ∃ (W : ℕ) (L : ℕ → ℕ),0<W ∧ (∀ n,3≤L n) ∧
        (∀ᶠ n : ℕ in atTop,log (1+(L n:ℝ))≤(cost t+ε)*(n*W:ℕ)) ∧
        Tendsto (fun n : ℕ => near_fraction (cyclic_menu (n*W) (L n)) (n*W) δ) atTop (𝓝 1) := by
  obtain ⟨t,⟨ht,eq⟩,only⟩ := parameter dp du
  obtain ⟨lo,hi⟩ := cost_bounds ht.1 ht.2
  refine ⟨t,ht,eq,fun u hu h => only u ⟨hu,h⟩,lo,hi,?_⟩
  intro ε ep
  rw [←eq]
  refine ⟨?_,attainment ht.1 ep le_rfl⟩
  intro G _ _ _ a b menu
  exact exclusion a b menu ht.1 ht.2.le ep

/-- Every positive exponential budget suffices at and above the Poisson empty fraction. -/
theorem typical {δ ε : ℝ} (cut : exp (-1)≤δ) (ep : 0<ε) :
    ∃ (W : ℕ) (L : ℕ → ℕ),0<W ∧ (∀ n,3≤L n) ∧
      (∀ᶠ n : ℕ in atTop,log (1+(L n:ℝ))≤ε*(n*W:ℕ)) ∧
      Tendsto (fun n : ℕ => near_fraction (cyclic_menu (n*W) (L n)) (n*W) δ) atTop (𝓝 1) := by
  simpa only [cost_one,zero_add] using attainment (t:=1) zero_lt_one ep (share_one ▸ cut)

end Green51EmptyBinFrontier

#print axioms Green51EmptyBinFrontier.attainment
#print axioms Green51EmptyBinFrontier.original
#print axioms Green51EmptyBinFrontier.typical
