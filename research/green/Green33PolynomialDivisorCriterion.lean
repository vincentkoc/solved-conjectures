import Green33PolynomialGapSieve
import Green33DefectPartition

/-! A local-to-global density criterion at bounded deficit for
all nonconstant polynomial size budgets with natural coefficients. -/
namespace Green33PolynomialBudgets
open Finset Filter Polynomial Green33OrderSieve Green33AbelianDefect Green33ReflectionRigidity
open scoped Classical Topology

def zeroDensity (E:ℕ→ℕ→Prop) (H:ℕ):Prop:=∀ b:ℕ→ℕ,
    Tendsto (fun V:ℕ=>(hitCount E H (b V) V:ℝ)/V) atTop (𝓝 0)

theorem zeroDensity.mono {E F:ℕ→ℕ→Prop} {H:ℕ} (rare:zeroDensity E H)
    (sub:∀ n,F H n → E H n) : zeroDensity F H := by
  intro b
  apply squeeze_zero (fun V=>div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _ (rare b)
  intro V
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have inc:hitCount F H (b V) V ≤ hitCount E H (b V) V:=by
    apply card_le_card
    intro i hi;obtain ⟨idx,w⟩:=mem_filter.mp hi
    exact mem_filter.mpr ⟨idx,sub _ w⟩
  exact_mod_cast inc

private theorem gap_density (A:ℕ[X]) (degree:0<A.natDegree) (H j B:ℕ)
    (loc:∀ p>B,p.Prime → Odd p → zeroDensity (fun H n=>occursAt H p (A.eval n)) H) :
    zeroDensity (fun H=>gapHit A H j) H := by
  intro b
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨S,ok,thin⟩:=polynomial_gap_period A degree j B (show 0<ε/4 by positivity)
  let M:=period S
  let cnt (p V:ℕ):ℕ:=hitCount (fun H n=>occursAt H p (A.eval n)) H (b V) V
  have mass:Tendsto (fun V:ℕ=>∑ p∈S,(cnt p V:ℝ)/V) atTop (𝓝 0):=by
    simpa [cnt] using tendsto_finsetSum S (fun p hp=>loc p (ok p hp).2 (ok p hp).1.1 (ok p hp).1.2.1 b)
  have high:∀ᶠ V:ℕ in atTop,(M.totient:ℝ)/(ε/4)<(V:ℝ):=tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  filter_upwards [mass.eventually_lt_const (show 0<ε/4 by positivity),high,eventually_ge_atTop 1] with V hits late vpos
  have pos:0<(V:ℝ):=by exact_mod_cast vpos
  have raw:(hitCount (fun H=>gapHit A H j) H (b V) V:ℝ)≤
      (∑ p∈S,(cnt p V:ℝ))+((((V/M:ℕ):ℝ))+1)*M.totient := by
    exact_mod_cast polynomial_gap_partition A H j (b V) V S (fun p hp=>(ok p hp).1)
  have bulk:(∑ p∈S,(cnt p V:ℝ))<(ε/4)*V:=by
    apply (div_lt_iff₀ pos).mp
    simpa only [sum_div] using hits
  have tiny:(M.totient:ℝ)<(ε/4)*V:=by linarith only [(div_lt_iff₀ (show 0<ε/4 by positivity)).mp late]
  have dr:(((V/M:ℕ):ℝ))*(M:ℝ)≤V:=by exact_mod_cast Nat.div_mul_le_self V M
  change (M.totient:ℝ)≤(ε/4)*M at thin
  have factor:=mul_le_mul_of_nonneg_left thin (Nat.cast_nonneg (α:=ℝ) (V/M))
  have times:=mul_le_mul_of_nonneg_left dr (show 0≤ε/4 by positivity)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) pos.le)]
  apply (div_lt_iff₀ pos).mpr
  nlinarith only [raw,bulk,tiny,factor,times,mul_pos ep pos]

private theorem split_gaps (A:ℕ[X]) (H V b:ℕ) :
    hitCount (fun H n=>occurs H (A.eval n)) H b V ≤
      ∑ j∈range (H+3),hitCount (fun H=>gapHit A H j) H b V := by
  let B (j:ℕ):=(range V).filter (fun i=>gapHit A H j (b+i))
  have sub:(range V).filter (fun i=>occurs H (A.eval (b+i)))⊆(range (H+3)).biUnion B:=by
    intro i hi
    obtain ⟨idx,q,w⟩:=mem_filter.mp hi
    obtain ⟨G,g,f,d,X,full,size,order,lo⟩:=w
    have upper:=order_bound X full
    rw [size,order] at upper
    let j:=(A.eval (b+i))^2+2-2*q
    refine mem_biUnion.mpr ⟨j,mem_range.mpr (by dsimp [j];omega),mem_filter.mpr ⟨idx,q,?_,?_⟩⟩
    · exact ⟨G,g,f,d,X,full,size,order,lo⟩
    · dsimp [j];omega
  exact (card_le_card sub).trans (card_biUnion_le ..)

/-- Bounded-deficit witnesses on a polynomial sequence of exact sizes have
upper Banach density zero if and only if this holds at each individual
odd prime divisor above some finite cutoff. -/
theorem polynomial_divisor_criterion (A:ℕ[X]) (degree:0<A.natDegree) (H:ℕ) :
    zeroDensity (fun H n=>occurs H (A.eval n)) H ↔
      ∃ B:ℕ,∀ p>B,p.Prime → Odd p → zeroDensity (fun H n=>occursAt H p (A.eval n)) H := by
  constructor
  · intro rare
    refine ⟨0,?_⟩
    intro p _ _ _
    exact rare.mono (fun n ⟨q,w,_⟩=>⟨q,w⟩)
  rintro ⟨B,loc⟩ b
  have upper:Tendsto (fun V:ℕ=>∑ j∈range (H+3),(hitCount (fun H=>gapHit A H j) H (b V) V:ℝ)/V) atTop (𝓝 0):=by
    simpa using tendsto_finsetSum (range (H+3)) (fun j _=>gap_density A degree H j B loc b)
  apply squeeze_zero (fun V=>div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _ upper
  intro V
  rw [←sum_div];apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast split_gaps A H V (b V)

#print axioms polynomial_divisor_criterion
end Green33PolynomialBudgets
