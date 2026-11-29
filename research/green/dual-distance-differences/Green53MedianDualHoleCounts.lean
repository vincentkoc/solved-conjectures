import Green53MedianDirectionErasures
import Green53MedianHoleCounts

/-! # An exponential hole budget stable under a positive fraction of erasures -/

open scoped Pointwise

namespace Green53DualDistancePairs
open Finset Real Green53Threshold Green53WalshSyndromeCounts Green53SparseFrameReadings Green53DirectionalPairs
open scoped Classical Pointwise
variable (I:Type*) [Fintype I] [DecidableEq I]

theorem hole_test {ε:ℝ} (ep:0<ε) : ∃ η:ℝ,0<η ∧ ∃ d N:ℕ,∀ n≥N,
    ∀ b:I→V (Fin n)≃ₗ[F]V (Fin n),frameRelations b d → ∀ (c:I→V (Fin n)) (T:Finset (V (Fin n))),
    (T.card:ℝ)/(2:ℝ)^n≤η → ((missingDirections b c T).card:ℝ)≤Fintype.card I*exp (ε*n) := by
  classical
  obtain ⟨M,δ,mn,dp,cost⟩ := mass_parameters ep
  obtain ⟨η,epos,d,N,near⟩ := cap_test I (v:=1-δ) (by linarith)
  refine ⟨η,epos,d,N+1,?_⟩
  intro n ge b free c T small
  have nN : N≤n := by omega
  have np : 0<n := by omega
  let E (i:I) := univ.filter (fun y:V (Fin n)=>(zeroDigits (b i y):ℝ)≤δ*n)
  have sub : missingDirections b c T ⊆ univ.biUnion E := by
    intro y hy
    obtain ⟨i,hi⟩ := near n nN b free c T small y (mem_sdiff.mp hy).2
    refine mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    have sum : (zeroDigits (b i y):ℝ)+(hammingDist (b i y) 0:ℝ)=n := by exact_mod_cast zero_and_one b y i
    have bd := (lt_div_iff₀ (show (0:ℝ)<n by exact_mod_cast np)).mp hi
    linarith
  have cnt : ((missingDirections b c T).card:ℝ)≤∑ i:I,((E i).card:ℝ) := by
    exact_mod_cast (card_le_card sub).trans (card_biUnion_le)
  have per (i:I) : ((E i).card:ℝ)≤exp (ε*n) := by
    apply (chart_small_digits (b i) mn).trans
    calc
      exp (M*δ*n)*(1+exp (-M))^n = exp ((M*δ+log (1+exp (-M)))*n) := by
        rw [add_mul,exp_add,mul_comm (log _) _,exp_nat_mul,exp_log (by positivity)]
      _ ≤ _ := exp_le_exp.mpr (mul_le_mul_of_nonneg_right cost (Nat.cast_nonneg _))
  exact cnt.trans ((sum_le_sum (fun i _=>per i)).trans_eq (by simp))
end Green53DualDistancePairs

#print axioms Green53DualDistancePairs.hole_test
