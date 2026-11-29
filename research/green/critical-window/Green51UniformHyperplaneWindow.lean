import Green51UniformPoissonPointMass
import Green51UniqueDirectionSlice

/-! # The fixed-size critical window for actual nonsumsets containing a hyperplane -/

open scoped Pointwise

namespace Green51PoissonRows
open Green51HyperplaneAsymptotic Green51BoundaryPairs Green51ProfileLaws Green51HyperplaneRoots Finset Filter Real
open scoped Classical Pointwise Topology
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

theorem selected_layer (k : ℕ) (pos : 0<k) (large : 1<Fintype.card V) :
    (selected V {k}).card=(layer (tailRows V 1) k).card := by
  rw [selected_card]
  congr 1
  ext B
  simp only [badRows,layer,tailRows,mem_filter,mem_univ,true_and,mem_singleton]
  constructor
  · rintro ⟨hb,sz⟩
    exact ⟨card_pos.mpr ((hit_row large B).2 (Or.inr hb)),sz⟩
  · rintro ⟨hp,sz⟩
    have ne : B≠∅ := (card_pos.mp (sz ▸ pos)).ne_empty
    exact ⟨((hit_row large B).1 (card_pos.mp hp)).resolve_left ne,sz⟩

theorem unique_layer (k : ℕ) : uniqueRows V k=layer (exactRows V 1) k := by
  ext B
  simp [uniqueRows,menu,layer,exactRows,and_comm]

theorem critical_size_valid (k : ℕ → ℕ) {t : ℝ}
    (center : Tendsto (fun n => (k n:ℝ)^2/(2*(volume n:ℝ))-Real.log (volume n)) atTop (𝓝 t)) :
    ∀ᶠ n in atTop, 0<k n ∧ k n≤volume n := by
  have vol := tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp volume_grows
  have rise := center.add_atTop (Real.tendsto_log_atTop.comp vol)
  have g : Tendsto (fun n => (k n:ℝ)^2/(2*(volume n:ℝ))) atTop atTop := by simpa using rise
  have cn : Tendsto (fun n => (volume n:ℝ)*(inclusionRate k n)^2/2-Real.log (volume n)) atTop (𝓝 t) := by
    apply center.congr
    intro n
    have hp : 0<(volume n:ℝ) := by exact_mod_cast Fintype.card_pos
    dsimp [inclusionRate]
    field_simp <;> ring
  have positive : ∀ᶠ n in atTop, 0 ≤ inclusionRate k n := Eventually.of_forall fun _ => by unfold inclusionRate; positivity
  have small := (critical_parameters _ _ vol positive cn).2.2.eventually_lt_const (by norm_num : (0:ℝ)<1)
  filter_upwards [g.eventually_gt_atTop 0,small] with n hp hn
  have volpos : 0<(volume n:ℝ) := by exact_mod_cast Fintype.card_pos
  constructor
  · by_contra! q
    simp [show k n=0 by omega] at hp
  · exact_mod_cast ((div_lt_one volpos).mp hn).le

theorem fixed_hyperplane_window (k : ℕ → ℕ) {t : ℝ}
    (center : Tendsto (fun n => (k n:ℝ)^2/(2*(volume n:ℝ))-Real.log (volume n)) atTop (𝓝 t)) :
    Tendsto (fun n => ((selected (Half n) {k n}).card:ℝ)/((volume n).choose (k n):ℝ))
      atTop (𝓝 (1-Real.exp (-Real.exp (-t)))) := by
  have lim := fixed_tail_limit k center 1
  simp only [poissonTail,sum_range_one,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,one_mul] at lim
  apply lim.congr'
  filter_upwards [critical_size_valid k center,volume_grows.eventually_gt_atTop 1] with n good big
  rw [selected_layer (k n) good.1 big]
  rfl

end Green51PoissonRows

#print axioms Green51PoissonRows.selected_layer
#print axioms Green51PoissonRows.unique_layer
#print axioms Green51PoissonRows.critical_size_valid
#print axioms Green51PoissonRows.fixed_hyperplane_window
