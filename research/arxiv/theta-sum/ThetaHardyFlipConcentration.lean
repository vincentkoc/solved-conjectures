import ThetaHardyFlipSeparation
import Mathlib.NumberTheory.Bertrand

/-! Uniform concentration estimates for the signed Hardy mark from lacunary prime flips. -/
noncomputable section
open Filter Topology MeasureTheory Set Real
namespace Arxiv.«2501.03234».ThetaHardyFlipConcentration
open ThetaProfiniteUnits ThetaHardyPowerFunction ThetaHardyFlipTerms ThetaPrimeCoordinateFlip
open ThetaHardyFlipSeparation

def event (d t r : ℝ) := {x : G | |mark d x-t| ≤ r}
def mass (d t r : ℝ) := haar.real (event d t r)

lemma meas {d : ℝ} (hd : 0<d) (t r : ℝ) : MeasurableSet (event d t r) :=
  measurableSet_le (((continuous_mark hd).sub continuous_const).abs.measurable) measurable_const

lemma mono {a b : ℝ} (h : a ≤ b) (d t : ℝ) : mass d t a ≤ mass d t b :=
  measureReal_mono (fun _ hx => le_trans hx h) (measure_ne_top _ _)

lemma halve {p : ℕ} (hp : p.Prime) (ho : p%2=1) {d : ℝ} (hd : 1 ≤ d) (t r R : ℝ)
    (hr : 2*r<(7/8)*scale p d) (hR : r+(25/8)*scale p d ≤ R) :
    2*mass d t r ≤ mass d t R := by
  let A := event d t r
  let B := (fun x => flip hp*x) ⁻¹' A
  have mA := meas (show 0<d by linarith) t r
  have mB : MeasurableSet B := (measurable_const_mul (flip hp)) mA
  have eq : haar.real B=haar.real A := congrArg ENNReal.toReal
    ((measurePreserving_mul_left haar (flip hp)).measure_preimage mA.nullMeasurableSet)
  have disj : Disjoint A B := Set.disjoint_left.mpr fun x ha hb => by
    have H := (displacement hp ho hd x).1
    have h := abs_sub_le (mark d (flip hp*x)) t (mark d x)
    change |mark d x-t| ≤ r at ha
    change |mark d (flip hp*x)-t| ≤ r at hb
    rw [abs_sub_comm t (mark d x)] at h
    linarith only [ha,hb,H,h,hr]
  have incl : A ∪ B ⊆ event d t R := by
    intro x hx
    rcases hx with h|h
    · change |mark d x-t| ≤ r at h
      change |mark d x-t| ≤ R
      linarith only [h,scale_pos hp d,hR]
    · change |mark d (flip hp*x)-t| ≤ r at h
      have H := (displacement hp ho hd x).2
      have q := abs_sub_le (mark d x) (mark d (flip hp*x)) t
      rw [abs_sub_comm (mark d x) (mark d (flip hp*x))] at q
      change |mark d x-t| ≤ R
      linarith only [h,H,q,hR]
  have H := measureReal_mono (μ:=haar) incl (measure_ne_top _ _)
  rw [measureReal_union disj mB,eq] at H
  exact (two_mul _).le.trans H

def laterPrime (n : ℕ) := if h : n=0 then 3 else (Nat.exists_prime_lt_and_le_two_mul (4*n) (by omega)).choose
lemma next_spec {n : ℕ} (hn : 0<n) : (laterPrime n).Prime ∧ 4*n<laterPrime n ∧ laterPrime n ≤ 8*n := by
  unfold laterPrime
  rw [dif_neg hn.ne']
  obtain ⟨h,a,b⟩ := (Nat.exists_prime_lt_and_le_two_mul (4*n) (by omega)).choose_spec
  exact ⟨h,a,by omega⟩

def sequence : ℕ → ℕ
  | 0 => 3
  | n+1 => laterPrime (sequence n)

lemma three_le (n : ℕ) : 3 ≤ sequence n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := (next_spec (show 0<sequence n by omega)).2.1
    change 3 ≤ laterPrime (sequence n)
    omega

lemma prime (n : ℕ) : (sequence n).Prime := by
  cases n with
  | zero => exact Nat.prime_three
  | succ n => exact (next_spec (show 0<sequence n from (by have := three_le n;omega))).1

lemma upper (n : ℕ) : sequence n ≤ 3*8^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h := (next_spec (show 0<sequence n from (by have := three_le n;omega))).2.2
    rw [pow_succ]
    exact h.trans (by nlinarith only [ih])

#print axioms halve
#print axioms upper
end Arxiv.«2501.03234».ThetaHardyFlipConcentration
