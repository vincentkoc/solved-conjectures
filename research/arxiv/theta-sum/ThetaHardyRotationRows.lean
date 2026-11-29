import ThetaHardyRotationQuotients
import FormalConjectures.Arxiv.«2501.03234».ArithmeticSumS

/-! The canonical integer Hardy row is one minus the half-interval discrepancy of its rotation. -/
noncomputable section
open Finset
namespace Arxiv.«2501.03234».ThetaHardyRotationRows
open ThetaHardyRotationBlock

def slope (h p : ℕ) : ℝ := ((h:ℝ)+p)/(2*p)

lemma phase_eq (x : ℝ) : phase x=if ⌊2*x⌋%2=0 then 1 else -1 := by
  have divtwo (y : ℝ) : ⌊y/2⌋=⌊y⌋/2 := by simpa using Int.floor_div_natCast y 2
  have a : ⌊x⌋=⌊2*x⌋/2 := by
    rw [←divtwo,show 2*x/2=x by ring]
  have b : ⌊x+1/2⌋=(⌊2*x⌋+1)/2 := by
    rw [←Int.floor_add_one,←divtwo]
    congr 1;push_cast;ring
  unfold phase
  rw [a,b]
  split_ifs <;> omega

lemma term (h p j : ℕ) (hp : 0<p) :
    phase ((j:ℝ)*slope h p)= -(-1:ℤ)^(j+1+⌊(h*j:ℚ)/p⌋₊) := by
  have d : (p:ℝ)≠0 := Nat.cast_ne_zero.mpr hp.ne'
  have e : 2*((j:ℝ)*slope h p)=((h*j:ℕ):ℝ)/p+j := by
    unfold slope;push_cast;field_simp <;> ring
  have z : ⌊(((h*j:ℕ):ℝ)/p)⌋=(h*j/p:ℕ) := by
    rw [Int.floor_div_natCast,Int.floor_natCast,Int.natCast_ediv]
  have w : ⌊(h*j:ℚ)/p⌋₊=h*j/p := by rw [←Nat.cast_mul,Nat.floor_div_eq_div]
  rw [phase_eq,e,Int.floor_add_natCast,z,w]
  rcases Nat.even_or_odd (j+1+h*j/p) with ev|od
  · rw [ev.neg_one_pow,if_neg (by have := Nat.even_iff.mp ev;omega)]
  · rw [od.neg_one_pow,if_pos (by have := Nat.odd_iff.mp od;omega)]
    norm_num

theorem original (h p : ℕ) (hp : 0<p) : S' h p=1-block (slope h p) 0 p := by
  unfold block S'
  simp only [zero_add]
  rw [sum_range_eq_add_Ico _ hp]
  simp only [Nat.cast_zero,zero_mul]
  have z : phase 0=1 := by norm_num [phase]
  rw [z,sum_congr rfl (fun j (_ : j∈Ico 1 p) => term h p j hp),sum_neg_distrib]
  ring

end Arxiv.«2501.03234».ThetaHardyRotationRows
#print axioms Arxiv.«2501.03234».ThetaHardyRotationRows.original
