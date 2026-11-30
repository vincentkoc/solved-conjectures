import Green39PrimeCompositeSeparation
import Green39IntervalWindowWitness
import Green39FixedConfidenceThreshold

/-!
# The prime-order fixed-confidence window

The optimal prescribed cost in every growing prime cyclic group is k log k + Oρ(k).
The two constants in the bracket quantify the loss from the second-moment and interval bounds.
-/

open Real Finset Filter Topology Green39FixedConfidenceThreshold Green39PrimeWindowEnvelope
open Green39IndependentSliceProbability Green39SharpAffineHoles Green39CouponWindowScale
open scoped Pointwise Classical

namespace Green39PrimeFixedConfidence

noncomputable local instance {p : ℕ} : DecidableEq (ZMod p) := Classical.decEq _

noncomputable def lowerConstant (ρ : ℝ) := log (ρ/(2*(1-ρ)))

noncomputable def upperConstant (ρ : ℝ) := -log (1-ρ)

private theorem lower {ρ a : ℝ} (rp : 0<ρ) (ro : ρ<1) (ha : a<lowerConstant ρ) :
    envelope a<ρ := by
  have sp : 0<1-ρ := sub_pos.mpr ro
  have pos : 0<2*(1-ρ) := by positivity
  have h := (lt_log_iff_exp_lt (div_pos rp pos)).mp ha
  have q := (lt_div_iff₀ pos).mp h
  unfold envelope
  apply (div_lt_iff₀ (show 0<2+exp (-a) by positivity)).mpr
  rw [exp_neg]
  apply (mul_lt_mul_iff_left₀ (exp_pos a)).mp
  field_simp
  nlinarith only [q]

theorem bracket {ρ a b : ℝ} (rp : 0<ρ) (ro : ρ<1)
    (ha : a<lowerConstant ρ) (hb : upperConstant ρ<b) :
    ∀ᶠ k : ℕ in atTop, ∀ (p : ℕ) [NeZero p], p.Prime → p.sqrt=k →
      ⌊(k:ℝ)*(log k+a)⌋₊ < minimum (ZMod p) k ρ ∧
        minimum (ZMod p) k ρ ≤ ⌊(k:ℝ)*(log k+b)⌋₊ := by
  let c := (upperConstant ρ+b)/2
  have cb : c<b := by dsimp [c]; linarith only [hb]
  have above : upperConstant ρ<c := by dsimp [c];linarith only [hb]
  have up : exp (-c)<1-ρ := (lt_log_iff_exp_lt (sub_pos.mpr ro)).mp (by
    unfold upperConstant at above;linarith only [above])
  have small := lower rp ro ha
  filter_upwards [uniform a (ρ-envelope a) (sub_pos.mpr small),
    Green39IntervalWindowWitness.witness c b cb,log_top.eventually_ge_atTop (-a)]
    with k low hi lk
  intro p inst pp root
  obtain ⟨T,tc,tail⟩ := hi p root
  have instEq : ZMod.decidableEq p = (inferInstance : DecidableEq (ZMod p)) := Subsingleton.elim ..
  rw [instEq] at tail
  have legal : k≤Fintype.card (ZMod p) := by simpa using (root ▸ Nat.sqrt_le_self p)
  have comp := complement_chance legal (fun A : Finset (ZMod p) => A+T=univ)
  have high : feasible (ZMod p) k ⌊(k:ℝ)*(log k+b)⌋₊ ρ :=
    ⟨T,tc,by linarith only [comp,up,tail]⟩
  let ex : ∃ m, feasible (ZMod p) k m ρ := ⟨_,high⟩
  rw [minimum, dif_pos ex]
  refine ⟨?_,Nat.find_min' ex high⟩
  by_contra! le
  obtain ⟨D,dc,yes⟩ := Nat.find_spec ex
  have bound : (D.card:ℝ) ≤ (k:ℝ)*(log k+a) :=
    (Nat.cast_le.mpr (dc.trans le)).trans (Nat.floor_le
      (mul_nonneg (Nat.cast_nonneg k) (by linarith only [lk])))
  have bad := low p pp root D bound
  linarith only [bad,yes]

#print axioms bracket

end Green39PrimeFixedConfidence
