import Erdos33ResidueHistogram

/-! The finite estimate gives the critical row constant uniformly in the
chosen complement and the residue. -/

open Filter Real Finset Erdos33ResidueHistogram Erdos33FiniteWeightedCover
  Erdos33ResidueDiscrepancy
open scoped Topology

namespace Erdos33UniformRowEstimate

theorem floor_limit (q : ℕ) (t : ℝ) :
    Tendsto (fun X : ℕ => floorScore q X t/sqrt X) atTop
      (𝓝 (2/(π/(2*q)+1/t))) := by
  have grow : Tendsto (fun X : ℕ => sqrt (X:ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have loss : Tendsto (fun X : ℕ => sqrt (t^2+2*q)/sqrt X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop grow
  let c := 2/(π/(2*q)+1/t)
  have lim := (tendsto_const_nhds (x:=c)).mul (tendsto_const_nhds (x:=(1:ℝ)) |>.sub loss)
  apply (show Tendsto (fun X : ℕ => c*(1-sqrt (t^2+2*q)/sqrt X)) atTop (𝓝 c) by simpa using lim).congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with X hx
  have rt : 0 < sqrt (X:ℝ) := sqrt_pos.2 (by exact_mod_cast hx)
  dsimp [c,floorScore]
  by_cases zero : π/(2*(q:ℝ))+1/t=0
  · rw [zero];simp
  · field_simp

theorem floor_choice {q : ℕ} [NeZero q] {c : ℝ} (lt : c<4*q/π) :
    ∃ t : ℝ, 0<t ∧ ∀ᶠ X : ℕ in atTop, c*sqrt X ≤ floorScore q X t := by
  have qp : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have inv : Tendsto (fun t : ℝ => 1/t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have lim : Tendsto (fun t : ℝ => 2/(π/(2*q)+1/t)) atTop (𝓝 (4*q/π)) := by
    have a := (tendsto_const_nhds (x:=π/(2*(q:ℝ)))).add inv
    have b := (tendsto_const_nhds (x:=(2:ℝ))).div a (by simpa using (ne_of_gt (div_pos pi_pos (by positivity : 0<2*(q:ℝ)))))
    have e : 2/(π/(2*(q:ℝ))+0)=4*q/π := by rw [add_zero];field_simp;norm_num
    exact e ▸ b
  obtain ⟨t,gt,tp⟩ := ((lim.eventually_const_lt lt).and (eventually_gt_atTop 0)).exists
  refine ⟨t,tp,?_⟩
  filter_upwards [(floor_limit q t).eventually_const_lt gt,eventually_ge_atTop (1:ℕ)] with X good xp
  exact ((lt_div_iff₀ (sqrt_pos.2 (by exact_mod_cast xp : (0:ℝ)<X))).mp good).le

theorem uniform_lower {q : ℕ} [NeZero q] {c : ℝ} (lt : c<4*q/π) :
    ∀ᶠ X : ℕ in atTop, ∀ A : Finset ℕ, (∀ a∈A,a ≤ X) → covers A X →
      ∀ i : ZMod q,c*sqrt X ≤ score (fun r => (count A r:ℝ)) i := by
  obtain ⟨t,tp,ev⟩ := floor_choice lt
  filter_upwards [ev,eventually_ge_atTop q] with X h large
  intro A old cv i
  exact h.trans (lower (by omega) A old cv i tp)

end Erdos33UniformRowEstimate
