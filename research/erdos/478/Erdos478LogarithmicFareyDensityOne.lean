import Erdos478ArbitrarilySlowFareyEndpoint

/-! # Ordinary prime-density-one factorial images with a concrete double-logarithmic loss -/
namespace Erdos478.LogFarey
open Finset Real Filter Topology AnchorQuotients RisingOverlaps
open scoped Classical
noncomputable section

def goodPrimes (B : ℕ → ℕ) := {p : ℕ | p.Prime ∧ Good (chosenLevel B) p}

theorem full_image_limit (B : ℕ → ℕ) (grows : Tendsto B atTop atTop) :
    Tendsto (fun p => (((chosenIndices B p).image fun i => i.factorial%p).card:ℝ)/(chosenIndices B p).card)
      (atTop⊓Filter.principal (goodPrimes B)) (𝓝 1) := by
  let F := atTop⊓Filter.principal (goodPrimes B)
  let I := chosenIndices B
  let D (p : ℕ) := ((I p).image fun i => i.factorial%p).card
  obtain ⟨_,small,geom⟩ := slow_endpoint B grows
  have inf : F≤atTop := inf_le_left
  have regular : ∀ᶠ p in F,p∈goodPrimes B := Filter.Eventually.filter_mono (show F≤Filter.principal (goodPrimes B) from inf_le_right) (by simp)
  have below : ∀ᶠ p in F,1-shareLoss (chosenLevel B p)≤(D p:ℝ)/(I p).card := by
    filter_upwards [regular,geom.filter_mono inf] with p hp bound
    obtain ⟨pr,good⟩ := hp
    obtain ⟨_,area,loss⟩ := bound pr good
    have yp : 0<logScale p := div_pos (Nat.cast_pos.mpr pr.pos) (log_pos (Nat.one_lt_cast.mpr pr.one_lt))
    have prod := (rpow_pos_of_pos yp (2/5)).trans_le area
    have ip : 0<(I p).card := by
      by_contra! no
      have z : (chosenIndices B p).card=0 := Nat.eq_zero_of_le_zero no
      rw [z,Nat.cast_zero,mul_zero] at prod
      exact (lt_irrefl _ prod)
    apply (le_div_iff₀ (Nat.cast_pos.mpr ip)).mpr
    change ((I p).card:ℝ)-D p≤(I p).card*shareLoss (chosenLevel B p) at loss
    linarith only [loss]
  have above (p : ℕ) : (D p:ℝ)/(I p).card≤1 :=
    div_le_one_of_le₀ (by exact_mod_cast card_image_le) (Nat.cast_nonneg _)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' _ tendsto_const_nhds below (Filter.Eventually.of_forall above)
  simpa only [sub_zero] using (tendsto_const_nhds (x:=(1:ℝ))).sub (small.mono_left inf)

def doubleLog (p : ℕ) := Nat.log 2 (Nat.log 2 p)+1

theorem double_log_grows : Tendsto doubleLog atTop atTop := by
  have lg : Tendsto (Nat.log 2) atTop atTop := by
    apply tendsto_atTop.mpr
    intro n
    filter_upwards [eventually_ge_atTop (2^n)] with p h
    exact (Nat.le_log_iff_pow_le (by decide) (ne_of_gt ((show 0<(2:ℕ)^n by positivity).trans_le h))).mpr h
  exact tendsto_atTop_mono (fun p => Nat.le_succ (Nat.log 2 (Nat.log 2 p))) (lg.comp lg)

theorem double_log_endpoint :
    Tendsto (fun X : ℕ => (((Nat.primesLE X).filter (fun p => p∉goodPrimes doubleLog)).card:ℝ)/X.primeCounting) atTop (𝓝 0) ∧
    Tendsto (fun p => (((chosenIndices doubleLog p).image fun i => i.factorial%p).card:ℝ)/(chosenIndices doubleLog p).card)
      (atTop⊓Filter.principal (goodPrimes doubleLog)) (𝓝 1) ∧
    ∀ᶠ p : ℕ in atTop,p∈goodPrimes doubleLog →
      chosenIndices doubleLog p⊆Ico 1 p ∧
      ((p:ℝ)/log p)^(2/5:ℝ)≤2304*(doubleLog p:ℝ)*(chosenIndices doubleLog p).card := by
  obtain ⟨density,_,main⟩ := slow_endpoint doubleLog double_log_grows
  have same (X) : (Nat.primesLE X).filter (fun p => p∉goodPrimes doubleLog)=
      (Nat.primesLE X).filter (fun p => ¬Good (chosenLevel doubleLog) p) := by
    ext p
    simp only [mem_filter]
    exact and_congr_right fun h => by simp [goodPrimes,(Nat.mem_primesLE.mp h).2]
  simp only [same]
  exact ⟨density,full_image_limit _ double_log_grows,main.mono fun _ h g => ⟨(h g.1 g.2).1,(h g.1 g.2).2.1⟩⟩

#print axioms full_image_limit
#print axioms double_log_endpoint
end
end Erdos478.LogFarey
