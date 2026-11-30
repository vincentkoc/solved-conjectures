import ThetaHardyRowFactors

/-! Summing the exact row errors recovers the joint translated mark in every finite orbit mean. -/
noncomputable section
open Finset Filter Topology
namespace Arxiv.«2501.03234».ThetaHardyRowExpansionLimit
open ThetaProfiniteUnits ThetaHardyPowerFunction ThetaHardyPowerReflection ThetaHardyPrimeLinearization
open ThetaHardyRowInteractions ThetaHardyOrbitProduct ThetaHardyPrimeDamping ThetaHardyIndependentShifts

lemma draw_eq (l : List Prime) (f g : List Choice → ℂ)
    (agree : ∀ s,s.map Choice.prime=l.map Subtype.val → f s=g s) : draw l f=draw l g := by
  apply sub_eq_zero.mp
  rw [←subtract,←norm_le_zero_iff]
  exact norm_bound l _ (fun s hs => by simp [agree s hs])

lemma draw_limit {ι : Type*} {L : Filter ι} (l : List Prime) (f : ι → List Choice → ℂ) (g : List Choice → ℂ)
    (lim : ∀ s,Tendsto (fun i => f i s) L (𝓝 (g s))) :
    Tendsto (fun i => draw l (f i)) L (𝓝 (draw l g)) := by
  induction l generalizing f g with
  | nil => exact lim []
  | cons p l ih =>
    let : Fact p.1.Prime := ⟨p.2⟩
    let F (v : (ZMod p.1)ˣ) (i : ι) := draw l (fun s => f i (⟨p.1,p.2,v⟩::s))
    let G (v : (ZMod p.1)ˣ) := draw l (fun s => g (⟨p.1,p.2,v⟩::s))
    have h (v : (ZMod p.1)ˣ) : Tendsto (F v) L (𝓝 (G v)) :=
      ih _ _ (fun s => lim (⟨p.1,p.2,v⟩::s))
    exact (tendsto_finsetSum _ (fun v _ => h v)).const_smul (((p.1:ℝ)-1)⁻¹)

lemma sum_error {d : ℝ} (hd : 0<d) (x : G) (s : List Choice) : HasSum (fun z => error d z x s)
    (mark d (joint s*x)-mark d x-(s.map (displacement d x)).sum) := by
  have each (y : G) : HasSum (fun z => term d z y) (mark d y) := (summable_term hd y).hasSum
  have deltas (l : List Choice) : HasSum (fun z => (l.map (delta d z x)).sum) (l.map (displacement d x)).sum := by
    induction l with
    | nil => simp
    | cons c l ih => simpa only [List.map_cons,List.sum_cons,delta,displacement] using ((each (translation c*x)).sub (each x)).add ih
  exact ((each (joint s*x)).sub (each x)).sub (deltas s)

def approximant (d t : ℝ) (x : G) (R : Finset (ℕ×ℕ)) (s : List Choice) :=
  baseline d t x s*wave (t*∑ z∈R,error d z x s)

theorem limit {d : ℝ} (hd : 0<d) (t : ℝ) (x : G) (l : List Prime) :
    Tendsto (fun R => draw l (approximant d t x R)) atTop (𝓝 (draw l (direct d t x))) := by
  apply draw_limit
  intro s
  have wave_cont : Continuous wave := by unfold wave;fun_prop
  have h := (wave_cont.continuousAt.tendsto.comp ((sum_error hd x s).const_mul t)).const_mul (baseline d t x s)
  have eq : baseline d t x s*wave (t*(mark d (joint s*x)-mark d x-(s.map (displacement d x)).sum))=direct d t x s := by
    rw [baseline,←add_wave,direct]
    congr 1
    ring
  rw [←eq]
  exact h

#print axioms sum_error
#print axioms limit
end Arxiv.«2501.03234».ThetaHardyRowExpansionLimit
