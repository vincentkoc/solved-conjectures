import ThetaHardyOddPowerCenter
import ThetaHardyCrossoverMesh

/-! The center differs from the harmonic primitive by a quadrature error with a tail uniform in the degree. -/
noncomputable section
open Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyCrossoverQuadrature
open ThetaHardyOddPowerCenter ThetaHardyCrossoverPrimitive ThetaHardyCrossoverRows ThetaHardyCrossoverMesh

def part (k : ℕ) (d : ℝ) (N : ℕ) :=
  (∑ n∈range N,density k d (point n))-primitive k d (point N)/2
def offset (k : ℕ) (d : ℝ) := centerSum k d-(harmonic k:ℝ)/(2*d)

lemma point_grows : Tendsto point atTop atTop := by
  apply tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ)) _ tendsto_natCast_atTop_atTop
  intro n;unfold point;exact_mod_cast (by omega : n≤2*n+1)

lemma increment (k : ℕ) {d : ℝ} (hd : 0<d) (n : ℕ) :
    0≤part k d (n+1)-part k d n ∧
    part k d (n+1)-part k d n≤density k d (point n)-density k d (point (n+1)) := by
  have H := ThetaHardyCrossoverMesh.step k hd (ge_one n)
  rw [←next] at H
  simp only [part,sum_range_succ]
  constructor <;> linarith only [H.1,H.2]

lemma telescope (k : ℕ) {d : ℝ} (hd : 0<d) {n m : ℕ} (hm : n ≤ m) :
    0≤part k d m-part k d n ∧
    part k d m-part k d n≤density k d (point n)-density k d (point m) := by
  induction m,hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have s := increment k hd m
    constructor <;> linarith only [s.1,s.2,ih.1,ih.2]

theorem limit (k : ℕ) {d : ℝ} (hd : 0<d) :
    Tendsto (part k d) atTop (𝓝 (offset k d)) := by
  have h := (series hd k).tendsto_sum_nat.sub (((at_infty k hd).comp point_grows).div_const 2)
  change Tendsto (fun N => (∑ n∈range N,density k d (point n))-primitive k d (point N)/2) atTop _
  simpa only [Function.comp_apply,offset,div_div,mul_comm d 2] using h

theorem tail (k : ℕ) {d : ℝ} (hd : 0<d) (n : ℕ) :
    0≤offset k d-part k d n ∧ offset k d-part k d n≤1/point n := by
  have L := (limit k hd).sub_const (part k d n)
  refine ⟨ge_of_tendsto L ((eventually_ge_atTop n).mono fun m hm => (telescope k hd hm).1),?_⟩
  apply le_of_tendsto L
  filter_upwards [eventually_ge_atTop n] with m hm
  exact (telescope k hd hm).2.trans ((sub_le_self _ (bounded k hd (ge_one m)).1).trans (bounded k hd (ge_one n)).2)

theorem finite_bound (k : ℕ) {d : ℝ} (hd : 0<d) : 0≤offset k d ∧ offset k d≤1 := by
  simpa [part,starts,at_one] using tail k hd 0

#print axioms limit
#print axioms tail
#print axioms finite_bound
end Arxiv.«2501.03234».ThetaHardyCrossoverQuadrature
