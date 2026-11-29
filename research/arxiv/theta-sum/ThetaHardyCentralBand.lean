import ThetaHardyWideningBand
import ThetaHardySubthresholdMass

/-! The original sum localizes outside a growing central band whose positive and negative masses both diverge. -/
noncomputable section
open Real Filter Topology Set
namespace Arxiv.«2501.03234».ThetaHardyCentralBand
open ThetaPrimeDensity ThetaPrimeProgressions ThetaHardyWideningTests ThetaHardyBandLocalization

def along (E : ℕ → Prop) : Filter ℕ := atTop ⊓ 𝓟 {p | p.Prime ∧ ¬E p}

lemma progression {E : ℕ → Prop} (e : Summable (primeRecip E)) {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    ¬Summable (primeRecip (fun p => (p:ZMod q)=a ∧ ¬E p)) := by
  classical
  intro h
  apply residue_primeRecip_diverges ha
  apply Summable.of_nonneg_of_le (fun p => by unfold primeRecip;split_ifs <;> positivity) _ (h.add e)
  intro p
  by_cases pr : p.Prime <;> by_cases a₀ : (p:ZMod q)=a <;> by_cases ex : E p <;> simp [primeRecip,pr,a₀,ex]

lemma limits {w : ℕ → ℕ} {E : ℕ → Prop} (grow : Tendsto w atTop atTop)
    (h : ∀ᶠ p : ℕ in atTop,¬E p → good (w p) p) :
    (∀ s : Bool,Tendsto (fun p => signedMass (w p) p s-(w p:ℝ)/π^2) (along E) (𝓝 0)) ∧
    Tendsto (fun p => inside p (lower (w p)) (upper (w p))/((p:ℝ)*log p)) (along E) (𝓝 0) ∧
    Tendsto (fun p => complement (w p) p) (along E) (𝓝 (1/2)) := by
  have le : along E≤atTop := inf_le_left
  have cle : along E≤𝓟 {p | p.Prime ∧ ¬E p} := inf_le_right
  have gp : ∀ᶠ p in along E,good (w p) p := by
    filter_upwards [h.filter_mono le,(le_principal_iff.mp cle : {p | p.Prime ∧ ¬E p} ∈ along E)] with p k mem
    exact k mem.2
  have nc := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (grow.mono_left le)
  have d : Tendsto (fun p => tol (w p)) (along E) (𝓝 0) :=
    (tendsto_const_nhds (x:=(1:ℝ))).div_atTop (nc.atTop_add (tendsto_const_nhds (x:=(1:ℝ))))
  have sign (s : Bool) : Tendsto (fun p => signedMass (w p) p s-(w p:ℝ)/π^2) (along E) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε e
    filter_upwards [gp,d.eventually (gt_mem_nhds e)] with p good small
    simpa only [Real.dist_eq,sub_zero] using ((good.1 s).trans small)
  have cancel := (sign false).sub (sign true)
  rw [sub_zero] at cancel
  refine ⟨sign,cancel.congr (fun p => ?_),?_⟩
  · simp only [sub_sub_sub_cancel_right]
    rw [signs p (show 0≤lower (w p) from (exp_pos _).le),sub_div]
    rfl
  · apply Metric.tendsto_nhds.mpr
    intro ε e
    filter_upwards [gp,d.eventually (gt_mem_nhds e)] with p good small
    simpa only [Real.dist_eq] using (good.2.trans small)

theorem original (r : ℕ → ℝ) (pace : Tendsto r atTop atTop) :
    ∃ w : ℕ → ℕ,Monotone w ∧ Tendsto w atTop atTop ∧ ∃ E : ℕ → Prop,
      (∀ᶠ p : ℕ in atTop,upper (w p)≤ min (r p) (log p)) ∧
      (∀ X : ℕ,2≤X → ((primeSet E X).card:ℝ)≤X/(log X*√(log X))) ∧
      Tendsto (fun X : ℕ => ((primeSet E X).card:ℝ)/Nat.primeCounting X) atTop (𝓝 0) ∧
      Summable (primeRecip E) ∧
      (∀ q : ℕ,∀ [NeZero q],∀ a : ZMod q,IsUnit a → ¬Summable (primeRecip (fun p => (p:ZMod q)=a ∧ ¬E p))) ∧
      (∀ s : Bool,Tendsto (fun p => signedMass (w p) p s-(w p:ℝ)/π^2) (along E) (𝓝 0)) ∧
      Tendsto (fun p => inside p (lower (w p)) (upper (w p))/((p:ℝ)*log p)) (along E) (𝓝 0) ∧
      Tendsto (fun p => outside p (lower (w p)) (upper (w p))/((p:ℝ)*log p)) (along E) (𝓝 (1/2)) := by
  obtain ⟨w,m,g,E,recip,finite,zero,all⟩ := ThetaHardyWideningBand.select r pace
  exact ⟨w,m,g,E,all.mono (fun p h => le_min h.1 h.2.1),finite,zero,recip,
    (fun _ _ _ ha => progression recip ha),limits g (all.mono (fun _ h => h.2.2))⟩

end Arxiv.«2501.03234».ThetaHardyCentralBand
#print axioms Arxiv.«2501.03234».ThetaHardyCentralBand.original
