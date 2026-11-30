import SubprimeTotalFactorTail
import SubprimeGrowingBox

/-! # A density-one set of multipliers gives fixed points simultaneously on a growing box -/

namespace Arxiv.«1207.5099».RayFixedPoints
open Finset Filter Real
open scoped Topology

/-- A single multiplier works for every positive ray in the indicated box. -/
def BoxFixed (M g : ℕ) : Prop :=
  ∀ x y : ℕ, 0<x → 0<y → max x y ≤ M →
    ∃ k t : ℕ, 1<t ∧ (step^[k]) (g*x,g*y)=(t,t) ∧ Function.IsFixedPt step (t,t)

open scoped Classical in
noncomputable def exceptions (M X : ℕ) := (Icc 1 X).filter (fun g ↦ ¬BoxFixed M g)

private theorem small_loss (X : ℕ) :
    (X.sqrt:ℝ)*log (log X) ≤ 2*X := by
  have xn := (Nat.cast_nonneg X : (0:ℝ)≤X)
  have sn := Real.sqrt_nonneg (X:ℝ)
  have upper := log_le_self (log_natCast_nonneg X)
  have rootLog := log_le_self sn
  rw [log_sqrt xn] at rootLog
  have le : (X.sqrt:ℝ) ≤ √(X:ℝ) := by
    apply (Real.le_sqrt (Nat.cast_nonneg _) xn).mpr
    exact_mod_cast Nat.sqrt_le' X
  have l : log (log X) ≤ 2*√(X:ℝ) := by linarith
  calc
    _ ≤ (X.sqrt:ℝ)*(2*√(X:ℝ)) := mul_le_mul_of_nonneg_left l (Nat.cast_nonneg _)
    _ ≤ √(X:ℝ)*(2*√(X:ℝ)) := mul_le_mul_of_nonneg_right le (by positivity)
    _ = _ := by nlinarith [Real.sq_sqrt xn]

theorem fixed_point_loss {a : ℝ} (an : 0≤a) (amax : a<1-log 2) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop, ∀ M : ℕ, (M:ℝ)≤exp ((log X)^a) →
      ((exceptions M X).card:ℝ)*log (log X) ≤ C*X := by
  classical
  have lp : 0<log (2:ℝ) := log_pos (by norm_num)
  let u := (1+(1-a)/log 2)/2
  have h : 1<(1-a)/log 2 := (lt_div_iff₀ lp).mpr (by linarith)
  have up : 1<u := by dsimp [u]; linarith
  have marg : a+u*log 2<1 := by
    have exactValue := div_mul_cancel₀ (1-a) lp.ne'
    dsimp only [u]
    nlinarith only [exactValue,amax]
  obtain ⟨C,cp,tail⟩ := total_upper_tail up
  refine ⟨C+2,by positivity,?_⟩
  have logtop := tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [tail,admissible_away_from_tail an marg,logtop.eventually_ge_atTop 0]
    with X ct threshold lpos M size
  let S := (range X).filter (fun i ↦ u*log (log X) ≤ ((i+1).primeFactorsList.length:ℝ))
  have count : (exceptions M X).card ≤ X.sqrt+S.card := by
    apply le_trans (b:=(range X.sqrt ∪ S).card)
    · apply card_le_card_of_injOn (fun g ↦ g-1)
      · intro g hg
        obtain ⟨inside,fail⟩ := mem_filter.mp hg
        obtain ⟨gp,gx⟩ := mem_Icc.mp inside
        change g-1∈range X.sqrt ∪ S
        apply mem_union.mpr
        by_cases tiny : g≤X.sqrt
        · exact Or.inl (mem_range.mpr (by omega))
        · right
          have large : X<g*g := lt_of_not_ge (fun le ↦ tiny (Nat.le_sqrt.mpr le))
          have mp : 0<M := by
            by_contra! nz
            apply fail
            intro x y hx hy bound
            omega
          have enough : ¬ (g.primeFactorsList.length:ℝ) ≤ u*log (log X) := by
            intro few
            have good := threshold M g mp size large few
            exact fail (fun _ _ hx hy bound ↦ all_rays_of_split good hx hy bound)
          refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
          rw [Nat.sub_add_cancel gp]
          exact (lt_of_not_ge enough).le
      · intro g hg h hh eq
        have h₁ := (mem_Icc.mp (mem_filter.mp hg).1).1
        have h₂ := (mem_Icc.mp (mem_filter.mp hh).1).1
        change g-1=h-1 at eq
        omega
    · simpa only [card_range] using card_union_le (range X.sqrt) S
  have b : ((exceptions M X).card:ℝ) ≤ X.sqrt+(S.card:ℝ) := by exact_mod_cast count
  change (S.card:ℝ)*log (log X) ≤ C*X at ct
  change 0≤log (log (X:ℝ)) at lpos
  have cap := mul_le_mul_of_nonneg_right b lpos
  nlinarith only [cap,ct,small_loss X]

theorem fixed_point_density {a : ℝ} (an : 0≤a) (amax : a<1-log 2)
    (M : ℕ → ℕ) (growth : ∀ᶠ X : ℕ in atTop, (M X:ℝ) ≤ exp ((log X)^a)) :
    Tendsto (fun X : ℕ ↦ ((exceptions (M X) X).card:ℝ)/X) atTop (𝓝 0) := by
  obtain ⟨C,cp,bound⟩ := fixed_point_loss an amax
  have lt := tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have lim : Tendsto (fun X : ℕ ↦ C/log (log X)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero,div_eq_mul_inv] using
      (tendsto_const_nhds (x:=C)).mul (tendsto_inv_atTop_zero.comp lt)
  apply squeeze_zero' _ _ lim
  · exact Eventually.of_forall (fun X ↦ by positivity)
  filter_upwards [eventually_ge_atTop (1:ℕ),lt.eventually_gt_atTop 0,growth,bound]
    with X one lp mg b
  exact (div_le_div_iff₀ (show 0<(X:ℝ) by exact_mod_cast (show 0<X by omega)) lp).mpr (b _ mg)

theorem fixed_box_density (M : ℕ) :
    Tendsto (fun X : ℕ ↦ ((exceptions M X).card:ℝ)/X) atTop (𝓝 0) := by
  let a := (1-log 2)/2
  have l : log (2:ℝ)<1 := by
    have := log_lt_sub_one_of_pos (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1)
    linarith
  have ap : 0<a := by dsimp [a]; linarith
  have top := tendsto_exp_atTop.comp ((tendsto_rpow_atTop ap).comp
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  exact fixed_point_density ap.le (by dsimp [a]; linarith) (fun _ ↦ M) (top.eventually_ge_atTop M)

/-- The pinned period predicate holds on every ray reached by the shared multiplier. -/
theorem box_periodic {M g : ℕ} (h : BoxFixed M g) {x y : ℕ} (hx : 0<x)
    (hy : 0<y) (bound : max x y≤M) : EventuallyPeriodic (g*x,g*y) := by
  obtain ⟨k,t,_,arrive,fix⟩ := h x y hx hy bound
  refine ⟨k,1,by decide,?_⟩
  simpa [arrive,Function.IsPeriodicPt] using fix

theorem original_type : (type_of% @Arxiv.«1207.5099».conjecture) ↔
    ∀ x y : ℕ, 0<x → 0<y → EventuallyPeriodic (x,y) := Iff.rfl

end Arxiv.«1207.5099».RayFixedPoints

#print axioms Arxiv.«1207.5099».RayFixedPoints.fixed_point_loss
#print axioms Arxiv.«1207.5099».RayFixedPoints.box_periodic
#print axioms Arxiv.«1207.5099».RayFixedPoints.original_type
#print axioms Arxiv.«1207.5099».RayFixedPoints.fixed_point_density
#print axioms Arxiv.«1207.5099».RayFixedPoints.fixed_box_density
