import Green53MedianBinomialTails
import Green53DualMedianShifts
import Green53TypicalMedianShifts

/-! # Exponentially few shifts have an atypical median pair frequency -/

open scoped Pointwise

namespace Green53DualDistancePairs
open Finset Filter Topology Real Green53Threshold Green53SparseFrameReadings Green53WalshSyndromeCounts Green53DirectionalPairs
open scoped Classical
variable {I:Type*} [Fintype I] [DecidableEq I] {n:ℕ}

noncomputable def atypical_frequency (b:I→V (Fin n)≃ₗ[F]V (Fin n)) (ε:ℝ) :=
  univ.filter (fun y:V (Fin n)=>∃ c:I→V (Fin n),ε≤|medianFraction b c y-(1/4)^Fintype.card I|)

theorem frequency_test (I:Type*) [Fintype I] [DecidableEq I] {ε:ℝ} (ep:0<ε) :
    ∃ ρ:ℝ,0<ρ ∧ ∃ d N:ℕ,∀ n≥N,∀ b:I→V (Fin n)≃ₗ[F]V (Fin n),frameRelations b d →
    ((atypical_frequency b ε).card:ℝ)/(2:ℝ)^n ≤ 2*Fintype.card I*exp (-ρ*n) := by
  classical
  let F (u:I→ℝ) := ∏ i,directionFactor (u i)
  have cont : Continuous F := by unfold F directionFactor;fun_prop
  have base : F (fun _=>1/2)=(1/4)^Fintype.card I := by simp only [F,factor_half,prod_const,card_univ]
  obtain ⟨δ,dp,close⟩ := Metric.continuousAt_iff.mp (cont.continuousAt (x:=fun _=>1/2)) (ε/2) (half_pos ep)
  obtain ⟨d,N,unif⟩ := profile_test I (half_pos ep)
  refine ⟨2*δ^2,by positivity,d,N+1,?_⟩
  intro n hn b free
  have sub : atypical_frequency b ε⊆atypical b δ := by
    intro y hy
    obtain ⟨c,hc⟩ := (mem_filter.mp hy).2
    by_contra miss
    have all (i:I) : |flippedRate b y i-1/2|<δ := by
      by_contra! hi
      exact miss (mem_filter.mpr ⟨mem_univ _,i,hi⟩)
    have near : dist (flippedRate b y) (fun _=>1/2)<δ := (dist_pi_lt_iff dp).mpr (fun i=>by simpa [Real.dist_eq] using all i)
    have sm := close near
    rw [Real.dist_eq,base] at sm
    have tri := abs_sub_le (medianFraction b c y) (F (flippedRate b y)) ((1/4)^Fintype.card I)
    have un := unif n (by omega) b free c y
    change |medianFraction b c y-F (flippedRate b y)|<ε/2 at un
    linarith
  apply (div_le_iff₀ (by positivity : (0:ℝ)<2^n)).mpr
  have count : ((atypical_frequency b ε).card:ℝ)≤(atypical b δ).card := by exact_mod_cast card_le_card sub
  exact (count.trans (atypical_exponential b dp (by omega))).trans_eq (by ring)

end Green53DualDistancePairs

#print axioms Green53DualDistancePairs.atypical_frequency
#print axioms Green53DualDistancePairs.frequency_test
