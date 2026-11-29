import Erdos478EndPrimeCount

/-! # A monotone cutoff at the logarithmic boundary of the end-window estimate -/
namespace Erdos478.EndWindows
open Finset Real Filter Topology
open scoped Classical
noncomputable section

def logDepth (H : ℕ) := log (2*((H:ℝ)+1))
def capacity (k : ℕ) (c : ℝ) (X : ℕ) :=
  Nat.findGreatest (fun h : ℕ => (h:ℝ)^k*(logDepth h)^c≤X) X

theorem logDepth_pos (H : ℕ) : 0<logDepth H := log_pos (by linarith [Nat.cast_nonneg (α:=ℝ) H])

theorem logDepth_mono : Monotone logDepth := by
  intro i j h
  apply log_le_log (by positivity)
  gcongr

theorem logDepth_top : Tendsto logDepth atTop atTop := by
  have shift : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x:=(1:ℝ)))
  have base := tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ)+1)
    (g:=fun n => 2*((n:ℝ)+1)) (fun n => by linarith [Nat.cast_nonneg (α:=ℝ) n]) shift
  exact tendsto_log_atTop.comp base

theorem capacity_mono (k : ℕ) (c : ℝ) : Monotone (capacity k c) := by
  intro a b h
  exact Nat.findGreatest_mono (fun _ q => q.trans (Nat.cast_le.mpr h)) h

theorem capacity_ge {k h p : ℕ} {c : ℝ} (hp : h≤p) (adm : (h:ℝ)^k*(logDepth h)^c≤p) :
    h≤capacity k c p := Nat.le_findGreatest hp adm

theorem capacity_top (k : ℕ) (c : ℝ) : Tendsto (capacity k c) atTop atTop := by
  apply tendsto_atTop.2
  intro H
  filter_upwards [eventually_ge_atTop H,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop
    ((H:ℝ)^k*(logDepth H)^c)] with X hx bound
  exact capacity_ge hx bound

theorem capacity_bound {k p : ℕ} {c : ℝ} (h : 0<capacity k c p) :
    ((capacity k c p:ℝ)^k)*(logDepth (capacity k c p))^c≤p :=
  Nat.findGreatest_of_ne_zero (P:=fun n : ℕ => (n:ℝ)^k*(logDepth n)^c≤p) rfl h.ne'

#print axioms capacity_mono
#print axioms capacity_top
#print axioms capacity_bound
end
end Erdos478.EndWindows
