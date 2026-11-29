import ThetaPrimeUnitLifts

/-! Finite lists of actual signed row moments and a prescribed residue converge to their profinite samples. -/
noncomputable section
open Filter Topology Set Real
namespace Arxiv.«2501.03234».ThetaFiniteHardyObservables
open ThetaPrimeUnitLifts ThetaPrimeUnitNeighborhoods ThetaHardyPowerFunction ThetaSignedHardyPower ThetaProfiniteUnits

abbrev Data (k : ℕ) := ℕ × (Fin k → ℝ)
def code (q : ℕ) (x : G) := address x q%q
def model {k : ℕ} (q : ℕ) (D : Fin k → ℝ) (x : G) : Data k := (code q x,fun i => mark (D i) x)
def actual {k : ℕ} (q : ℕ) (D : Fin k → ℝ) (p : ℕ) : Data k := (p%q,fun i => moment p (D i))

lemma code_cont (q : ℕ) : Continuous (code q) :=
  (continuous_of_discreteTopology : Continuous (fun v : U q => (v : ZMod q.factorial).val%q)).comp (continuous_projection q)

lemma model_cont {k : ℕ} (q : ℕ) {D : Fin k → ℝ} (hD : ∀ i,0<D i) : Continuous (model q D) :=
  (code_cont q).prodMk (continuous_pi (fun i => continuous_mark (hD i)))

lemma exact_code {q p : ℕ} (hq : 0<q) (hp : p.Prime) (h : q<p) : code q (point p)=p%q := by
  rw [code,fixed hp h,Nat.mod_mod_of_dvd _ (Nat.dvd_factorial hq le_rfl)]

theorem close {k q : ℕ} (hq : 0<q) {D : Fin k → ℝ} (hD : ∀ i,0<D i) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ p : ℕ in atTop,p.Prime → dist (actual q D p) (model q D (point p))<ε := by
  have h := (eventually_all_finset (Finset.univ : Finset (Fin k))).mpr (fun i _ => approximates (hD i) he)
  filter_upwards [h,eventually_gt_atTop q] with p H hn hp
  change max (dist (p%q) (code q (point p))) (dist (fun i => moment p (D i)) (fun i => mark (D i) (point p)))<ε
  rw [exact_code hq hp hn,dist_self,max_lt_iff,dist_pi_lt_iff he]
  exact ⟨he,fun i => by simpa [Real.dist_eq] using H i (Finset.mem_univ i) hp⟩

#print axioms close
end Arxiv.«2501.03234».ThetaFiniteHardyObservables
