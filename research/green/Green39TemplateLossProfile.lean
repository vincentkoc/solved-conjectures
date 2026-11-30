import Green39SplitAvoidance
import Green39PairedAvoidanceCounts

/-! # Excess conditional avoidance summed over all template differences -/

open Finset Green39SplitAvoidance Green39PrimeBinomialProfile Green39PairedAvoidanceCounts
open scoped Pointwise

namespace Green39TemplateLossProfile

def defect {p : ℕ} (T : Finset (ZMod p)) (d : ZMod p) : ℕ :=
  T.card-T.addConvolution (-T) d

def near {p : ℕ} [NeZero p] (T : Finset (ZMod p)) (L : ℕ) : Finset (ZMod p) :=
  univ.filter fun d => defect T d<L

theorem defect_le {p : ℕ} (T : Finset (ZMod p)) (d : ZMod p) : defect T d≤T.card :=
  Nat.sub_le ..

theorem excess {p : ℕ} [NeZero p] (hp : p.Prime) (T : Finset (ZMod p))
    (fit : 2*T.card≤p) (n k : ℕ) (mn : T.card≤n) (kn : k≤n) :
    (∑ d : ZMod p, (avoid n k (defect T d)-avoid n k T.card)) ≤
      1+2*((n-k:ℕ):ℝ)/((k:ℝ)+1) := by
  let u := n-T.card
  have id : u+T.card=n := by dsimp [u];omega
  have eq (d : ZMod p) : n-defect T d=u+T.addConvolution (-T) d := by
    have bound : T.addConvolution (-T) d≤T.card := addConvolution_le_card_left
    unfold defect;dsimp [u];omega
  have h := binomial hp T fit u k
  have j := triangle_bound u T.card k
  rw [id] at j
  have more := Nat.mul_le_mul_right (u.choose k) (Nat.sub_le p (2*T.card))
  have count : (∑ d : ZMod p, (n-defect T d).choose k) ≤
      p*u.choose k+n.choose k+2*n.choose (k+1) := by simp_rw [eq];omega
  have cr : (∑ d : ZMod p, ((n-defect T d).choose k:ℝ)) ≤
      (p:ℝ)*u.choose k+n.choose k+2*n.choose (k+1) := by exact_mod_cast count
  have den : 0<(n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos kn
  have step : (n.choose (k+1):ℝ)*((k:ℝ)+1)=(n.choose k:ℝ)*((n-k:ℕ):ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq n k
  have kp : 0<(k:ℝ)+1 := by positivity
  unfold avoid
  rw [sum_sub_distrib, ← sum_div, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  apply (sub_le_iff_le_add).mpr
  apply (div_le_iff₀ den).mpr
  change (∑ d : ZMod p, ((n-defect T d).choose k:ℝ)) ≤
    (1+2*((n-k:ℕ):ℝ)/((k:ℝ)+1)+(p:ℝ)*((u.choose k:ℝ)/(n.choose k:ℝ)))*n.choose k
  refine cr.trans_eq ?_
  field_simp
  nlinarith only [step]

#print axioms excess

end Green39TemplateLossProfile
