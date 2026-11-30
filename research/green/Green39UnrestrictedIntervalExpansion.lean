import Green39AllIntervalThickenings
import Green39ErosionPrimeWindow

/-! # An interval expansion window for all unrestricted prime cyclic complements -/

open Finset Real Filter Topology Green39IndependentSliceProbability Green39PrimeAffineThreshold
open Green39SliceExtensions Green39PrimeGapIntensity Green39PrimeDirectionTails Green39GapWindowScale Green39ProgressionErosion
open Green39AllIntervalThickenings Green39ErosionPrimeWindow
open scoped Classical Pointwise

namespace Green39UnrestrictedIntervalExpansion

noncomputable def probability (m : Prime → ℕ) (p : Prime) : ℝ :=
  let _ : Fact p.val.Prime := ⟨p.property⟩
  chance (wins (p:=p.val) (K p) (m p)) (K p)

private theorem tails : Tendsto (fun p : Prime => ((p.val+1:ℕ):ℝ)*p.val*(2/(p.val:ℝ)^4)+16/(J p:ℝ)^6) atTop (𝓝 0) := by
  have order := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp prime_order_top
  have cutoff := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp cutoff_top
  have inv := tendsto_const_nhds.div_atTop (a:=(1:ℝ)) order
  have invJ := tendsto_const_nhds.div_atTop (a:=(1:ℝ)) cutoff
  have h := (((inv.pow 2).add (inv.pow 3)).const_mul 2).add ((invJ.pow 6).const_mul 16)
  simp only [zero_pow (by decide : 2≠0),zero_pow (by decide : 3≠0),zero_pow (by decide : 6≠0),add_zero,mul_zero] at h
  apply h.congr
  intro p
  have pin : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  change 2*((1/(p.val:ℝ))^2+(1/(p.val:ℝ))^3)+16*(1/(J p:ℝ))^6=_
  push_cast
  congr 1
  · field_simp
  · ring

noncomputable def tested (n m : Prime → ℕ) (p : Prime) : ℝ :=
  let _ : Fact p.val.Prime := ⟨p.property⟩
  chance (wins (p:=p.val) (n p) (m p)) (K p)

theorem lower_test {c : ℝ} (low : c < -log 384) (n : Prime → ℕ)
    (scale : ∀ᶠ p : Prime in atTop,0<n p ∧ 1/2≤density 1 (K p)*((n p-1:ℕ):ℝ)) :
    Tendsto (tested n (width 1 c)) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (fun p => by unfold tested chance;positivity)) _ tails
  filter_upwards [parameters low,scale] with p ⟨_,j2,fit,sp,qp,_,large⟩ ⟨kp,cost⟩
  let _ : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨_,_,ub⟩ := Green39ExactDirectionTail.upper_sample (p:=p.val) rfl j2
    (wins (n p) (width 1 c p)) (fun _ _ h => monotone _ _ h)
  apply ub.trans (add_le_add _ le_rfl)
  apply bernoulli kp fit sp qp (by ring) cost
  convert large using 1
  dsimp [r,intensity,width]
  ring

theorem lower {c : ℝ} (low : c < -log 384) :
    Tendsto (probability (width 1 c)) atTop (𝓝 0) := by
  apply lower_test low K
  filter_upwards [parameters low] with p ⟨kp,_,_,_,_,cost,_⟩
  exact ⟨kp,cost⟩

private theorem transfer {p : ℕ} [Fact p.Prime] (k m : ℕ) (A : Finset (ZMod p))
    (win : Green39AdaptiveDirectionEvent.wins m A) : wins k (m+k) A := by
  obtain ⟨d,nz,h⟩ := win
  have eq : Green39DirectedGapMarks.progression d m=interval d m := by
    unfold Green39DirectedGapMarks.progression interval
    apply image_congr;intro i _
    change d*(i:ZMod p)=i • d
    rw [nsmul_eq_mul,mul_comm]
  refine ⟨d,nz,interval d m,eq ▸ h,?_⟩
  have sub : interval d m+interval d k⊆interval d (m+k) := by
    intro x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := mem_add.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨i+j,mem_range.mpr (Nat.add_lt_add (mem_range.mp hi) (mem_range.mp hj)),add_nsmul ..⟩
  exact (card_le_card sub).trans (by simpa [interval] using
    (card_image_le (f:=fun i : ℕ => i • d) (s:=range (m+k))))

theorem upper {c : ℝ} (high : log 8 < c) :
    Tendsto (probability (fun p => width 1 c p+K p)) atTop (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (Green39AdaptiveProgressionThreshold.critical_upper high).1
    tendsto_const_nhds
  · intro p
    let _ : Fact p.val.Prime := ⟨p.property⟩
    unfold Green39AdaptiveDirectionEvent.probability probability chance
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    exact card_le_card (show good (Green39AdaptiveDirectionEvent.wins (p:=p.val) (width 1 c p)) (K p)⊆
      good (wins (K p) (width 1 c p+K p)) (K p) from fun A ha =>
      Green39SliceExtensions.mem_good.mpr ⟨(Green39SliceExtensions.mem_good.mp ha).1,transfer _ _ _ (Green39SliceExtensions.mem_good.mp ha).2⟩)
  · intro p
    let _ : Fact p.val.Prime := ⟨p.property⟩
    have fit : K p ≤ Fintype.card (ZMod p.val) := by rw [ZMod.card];exact Nat.sqrt_le_self _
    have pair := Green39SharpAffineHoles.complement_chance fit (wins (K p) (width 1 c p+K p))
    have pos : 0 ≤ chance (fun A : Finset (ZMod p.val) => ¬wins (K p) (width 1 c p+K p) A) (K p) := by unfold chance;positivity
    unfold probability;linarith only [pair,pos]

#print axioms lower
#print axioms upper

end Green39UnrestrictedIntervalExpansion
