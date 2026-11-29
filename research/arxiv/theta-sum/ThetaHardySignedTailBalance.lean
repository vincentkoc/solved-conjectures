import ThetaHardySignedTailUniform
import ThetaHardyCentralBand

/-! Simultaneous bounds on the two original signed sums in every reduced prime progression. -/
noncomputable section
open Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardySignedTailBalance
open ThetaHardySignedTailSplit ThetaHardyPrimeExceptionFilter ThetaPrimeDensity ThetaPrimeProgressions
open ThetaHardySignedTailUniform (exceptional)

theorem original {a b ε : ℝ} (ha : 0<a) (he : 0<ε) :
    (∃ C : ℝ,0<C ∧ ∀ X : ℕ,2≤X → ((primeSet (exceptional a b ε) X).card:ℝ)≤C*X/(log X)^2) ∧
    Tendsto (fun X : ℕ => ((primeSet (exceptional a b ε) X).card:ℝ)/Nat.primeCounting X) atTop (𝓝 0) ∧
    Summable (primeRecip (exceptional a b ε)) ∧
    ∀ (q : ℕ) [NeZero q] (r : ZMod q),IsUnit r →
      ¬Summable (primeRecip (fun p => (p:ZMod q)=r ∧ ¬exceptional a b ε p)) := by
  have bound := ThetaHardySignedTailUniform.original (b:=b) ha he
  have sum := summable_primeRecip_of_count _ bound
  exact ⟨bound,density bound,sum,fun _ _ _ hr => ThetaHardyCentralBand.progression sum hr⟩

theorem positive {a b : ℝ} (ha : 0<a) : thin (fun p => ∃ t∈Set.Icc a b,
    high p t≤(p:ℝ)*log p/8 ∨ low p t≤(p:ℝ)*log p/8) := by
  apply mono (ThetaHardySignedTailUniform.original (b:=b) ha (by norm_num : (0:ℝ)<1/8))
  intro p pr wrong
  obtain ⟨t,mem,small⟩ := wrong
  refine ⟨t,mem,?_⟩
  have d : 0<(p:ℝ)*log p := mul_pos (Nat.cast_pos.mpr pr.pos) (log_pos (by exact_mod_cast pr.one_lt))
  have est (x : ℝ) (sm : x≤(p:ℝ)*log p/8) : 1/8≤|x/((p:ℝ)*log p)-1/4| := by
    have h : x/((p:ℝ)*log p)≤1/8 := (div_le_iff₀ d).mpr (by linarith)
    exact le_abs.mpr (Or.inr (by linarith))
  exact small.imp (est _) (est _)

end Arxiv.«2501.03234».ThetaHardySignedTailBalance
#print axioms Arxiv.«2501.03234».ThetaHardySignedTailBalance.original
#print axioms Arxiv.«2501.03234».ThetaHardySignedTailBalance.positive
