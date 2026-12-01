import Erdos33FiniteWeightedCover
import Erdos33ResidueDiscrepancy

/-! A finite lower certificate for each weighted row and a simultaneous
discrepancy estimate for all the classes of an odd modulus. -/

open Finset Real Erdos33SquareRootWeights Erdos33FiniteWeightedCover
  Erdos33ResidueDiscrepancy Erdos33OddDifferenceFibres

namespace Erdos33ResidueHistogram

def count {q : ℕ} [NeZero q] (A : Finset ℕ) (r : ZMod q) := (A.filter (fun a : ℕ => (a:ZMod q)=r)).card

theorem integrate {q : ℕ} [NeZero q] (A : Finset ℕ) (g : ZMod q → ℝ) :
    ∑ r : ZMod q,g r*(count A r:ℝ) = ∑ a∈A,g a := by
  classical
  simp only [count,card_eq_sum_ones,Nat.cast_sum,sum_filter,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  simp [apply_ite]

theorem counts {q : ℕ} [NeZero q] (A : Finset ℕ) :
    (∑ r : ZMod q,(count A r:ℝ))=A.card := by simpa using integrate A (fun _ : ZMod q => (1:ℝ))

noncomputable def floorScore (q X : ℕ) (t : ℝ) :=
  2*(sqrt X-sqrt (t^2+2*q))/(π/(2*q)+1/t)

theorem lower {q X : ℕ} [NeZero q] (large : q ≤ X+1) (A : Finset ℕ)
    (old : ∀ a∈A,a ≤ X) (cv : covers A X) (i : ZMod q) {t : ℝ} (tp : 0<t) :
    floorScore q X t ≤ score (fun r => (count A r:ℝ)) i := by
  let J := (X+1)/q-1
  have qp := NeZero.pos q
  have one : 1 ≤ (X+1)/q := (Nat.le_div_iff_mul_le qp).mpr (by simpa using large)
  have next : J+1=(X+1)/q := by dsimp [J];omega
  have up := Nat.mul_div_le (X+1) q
  have lo := Nat.lt_mul_div_succ (X+1) qp
  rw [←next] at up lo
  have bound : q*J+q ≤ X+1 := by nlinarith only [up]
  have close : X ≤ q*J+2*q := by nlinarith only [lo]
  have closeR : (X:ℝ) ≤ (q:ℝ)*J+2*q := by exact_mod_cast close
  have cmp := certificate bound A old cv i tp
  have a := sqrt_le_sqrt (show (X:ℝ) ≤ X+t^2 by nlinarith only [sq_nonneg t])
  have b := sqrt_le_sqrt (show (X:ℝ)+t^2-q*J ≤ t^2+2*q by linarith)
  have qr : (0:ℝ)<q := by exact_mod_cast qp
  unfold floorScore score
  rw [integrate,(div_le_iff₀ (by positivity))]
  linarith only [a,b,cmp]

theorem finite_discrepancy {q X : ℕ} [NeZero q] (odd : Odd q) (large : q ≤ X+1)
    (A : Finset ℕ) (old : ∀ a∈A,a ≤ X) (cv : covers A X) (r : ZMod q) {t : ℝ} (tp : 0<t) :
    |(count A r:ℝ)-(A.card:ℝ)/q| ≤ q*(A.card:ℝ)-floorScore q X t := by
  simpa only [counts] using discrepancy odd (fun r => (count A r:ℝ)) (floorScore q X t)
    (fun i => lower large A old cv i tp) r

theorem prime_score {p : ℕ} [hp : Fact p.Prime] (odd : Odd p) (A : Finset ℕ) (i : ZMod p) :
    score (fun r => (count A r:ℝ)) i=((p:ℝ)-1)*A.card+p*count A i := by
  have hp1 := hp.out.one_le
  simp only [score,prime_row odd,Nat.cast_add,Nat.cast_ite,Nat.cast_zero,Nat.cast_sub hp1,
    Nat.cast_one,add_mul,sum_add_distrib,←mul_sum,counts,ite_mul,zero_mul]
  simp

end Erdos33ResidueHistogram
