import Erdos478ManyHalfWitnesses
import Erdos478AbundantReflectedDeficit
import Erdos478AbundanceRate

/-! Quantitative factorial-image deficits in both halves after adversarial window erasures. -/
namespace Erdos478.RobustHalves
open Real Filter Finset EffectiveResolvent ReflectedOrbit
open scoped Classical
noncomputable section

def halfDeficit (p : ℕ) (S : Finset ℕ) := S.card - (S.image (fun j => j.factorial % p)).card

def resilientPrime (p H : ℕ) (T a : ℝ) : Prop :=
  p.Prime ∧ ∀ J ∈ ({Ico 1 (p/2), Ioo (p/2) p} : Finset (Finset ℕ)),
    ∀ W : Finset (Finset ℕ), (∀ w ∈ W, ∀ x ∈ w, ∀ y ∈ w, x ≤ y + H) →
      T ≤ ((halfDeficit p (J \ W.biUnion id) + W.card : ℕ) : ℝ)*a

theorem half_witness_resilient {n H p : ℕ} {T a : ℝ} (w : HalfWitness n H p)
    (scale : 2*T ≤ ((n*(n+1) : ℕ) : ℝ)*a) (pos : 0 ≤ a) : resilientPrime p H T a := by
  refine ⟨w.1,?_⟩
  intro J hj W width
  have bound := w.2 J hj W width
  let S := J \ W.biUnion id
  change (S.image (fun j => j.factorial % p)).card + pairCount n ≤ S.card + W.card at bound
  have loss : pairCount n ≤ halfDeficit p S + W.card := by unfold halfDeficit; omega
  have num : ((n*(n+1) : ℕ) : ℝ) = 2*(pairCount n : ℝ) := by exact_mod_cast (twice_pairCount n).symm
  have lim := mul_le_mul_of_nonneg_right (show (pairCount n : ℝ) ≤ ((halfDeficit p S + W.card : ℕ) : ℝ) by exact_mod_cast loss) pos
  rw [num] at scale
  linarith only [lim,scale]

/-- The common diameter and the prime count both exceed a double exponential. Each erased
set may be chosen after the prime and the half, and costs at most one unit of deficit. -/
theorem abundant_resilient_primes {ε : ℝ} (slack : 0 < ε) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ X : ℕ in atTop, let T := log (log X)
      ∃ H : ℕ, exp (exp (γ*T/log T)) ≤ H ∧
        H < ((range (X+1)).filter (fun p => resilientPrime p H T (log T-log (log T)+log 8-3+ε))).card := by
  obtain ⟨d,large⟩ := exists_nat_gt (8*log 2/ε)
  have dp : 0 < (d:ℝ) := lt_trans (by positivity) large
  have dn : 0 < d := by exact_mod_cast dp
  have cost : 4*log 2/d ≤ ε/2 := by apply (div_le_iff₀ dp).mpr; linarith only [(div_lt_iff₀ slack).mp large]
  let γ : ℝ := 1/(32*d)
  refine ⟨γ,by dsimp [γ]; positivity,?_⟩
  have tt : Tendsto (fun X : ℕ => log (log X)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [abundant_reflected_gaps d (16*d) (half_pos slack),
    tt.eventually_gt_atTop 0,(tendsto_log_atTop.comp (tendsto_log_atTop.comp tt)).eventually_ge_atTop
      (log 8-3+ε)] with X important positive largeLog
  let T := log (log X)
  let a := log T-log (log T)+log 8-3+ε
  change 0 < T at positive
  change log 8-3+ε ≤ log (log T) at largeLog
  obtain ⟨tp,n,largeN,np,hl,count⟩ := important
  change 0 < log T at tp
  let Q := n*(n+1)
  have qp : 0 < (Q:ℝ) := Nat.cast_pos.mpr (Nat.mul_pos np (Nat.succ_pos _))
  have qa : 2*T ≤ (Q:ℝ)*a := by
    rw [show (Q:ℝ) = (n:ℝ)*(n+1) by simp [Q]]
    apply hl.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    dsimp [a,T]
    linarith only [cost]
  have apos : 0 ≤ a := by by_contra! neg; linarith [mul_neg_of_pos_of_neg qp neg]
  have qscale := qa.trans (mul_le_mul_of_nonneg_left (show a ≤ log T by dsimp [a]; linarith only [largeLog]) qp.le)
  let H := tower (Q/(8*d))
  have nd : n ≤ Q := by simpa [Q] using Nat.mul_le_mul_left n (show 1 ≤ n+1 by omega)
  have hh := count_exponential (n := Q) (by omega : 0 < 8*d) (by omega : 2*(8*d) ≤ Q)
  have conv : γ*T/log T ≤ 2*(Q:ℝ)/(16*((8*d : ℕ):ℝ)) := by
    simp only [Nat.cast_mul,Nat.cast_ofNat]
    dsimp [γ]
    field_simp [dp.ne',tp.ne']
    linarith only [qscale]
  have many := many_half_witnesses dn (by omega : 8*d ≤ n) count
  refine ⟨H,(exp_le_exp.mpr (exp_le_exp.mpr conv)).trans (hh.trans_eq ?_),many.trans_le ?_⟩
  · simp [H,tower]
  · apply card_le_card
    intro p hp
    obtain ⟨le,w⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨le,half_witness_resilient w qa apos⟩

#print axioms halfDeficit
#print axioms resilientPrime
#print axioms half_witness_resilient
#print axioms abundant_resilient_primes
end
end Erdos478.RobustHalves
