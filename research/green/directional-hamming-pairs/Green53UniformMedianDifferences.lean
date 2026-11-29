import Green53AntipodalProfiles

/-! # The direction-dependent representation profile at the exact median -/

open scoped Pointwise

namespace Green53DirectionalPairs
open Finset Filter Topology Green53Threshold Green53WalshSyndromeCounts Green53SparseFrameReadings
open scoped Classical
variable {I:Type*} [Fintype I] [DecidableEq I]

theorem median_profile (b:(n:ℕ)→I→V (Fin n)≃ₗ[F]V (Fin n)) (c:(n:ℕ)→I→V (Fin n)) (y:(n:ℕ)→V (Fin n))
    (D:ℕ→ℕ) (sp:Tendsto (fun n=>(D n:ℝ)/Real.sqrt n) atTop (𝓝 0))
    (inc:∀ᶠ n in atTop,∀ j:Fin n,(univ.filter (fun e:I×Fin n=>b n e.1 (Pi.single j 1) e.2≠0)).card≤D n)
    (disj:∀ᶠ n in atTop,Function.Injective (fun e:I×Fin n=>row (b n e.1) e.2)) :
    Tendsto (fun n=>medianFraction (b n) (c n) (y n) -
      ∏ i,directionFactor (flippedRate (b n) (y n) i)) atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro f hf
  let u (k:ℕ) : I→ℝ := flippedRate (b (f k)) (y (f k))
  have inside (k:ℕ) : u k∈Set.univ.pi (fun _ : I=>Set.Icc (0:ℝ) 1) := fun i _=>rate_bounds _ _ i
  obtain ⟨v,hv,g,hg,limit⟩ := (isCompact_univ_pi (fun _ : I=>isCompact_Icc (α:=ℝ))).tendsto_subseq inside
  let m := f ∘ g
  have mg := hf.comp hg.tendsto_atTop
  have coord (i:I) : Tendsto (fun n=>flippedRate (b (m n)) (y (m n)) i) atTop (𝓝 (v i)) :=
    (continuous_apply i).continuousAt.tendsto.comp limit
  have pred := fixed_rates m mg (fun n=>b (m n)) (fun n=>c (m n)) (fun n=>y (m n)) (D ∘ m)
    (sp.comp mg) (mg.eventually inc) (mg.eventually disj) v (fun i=>(hv i (Set.mem_univ _)).1)
    (fun i=>(hv i (Set.mem_univ _)).2) coord
  have cont : Continuous directionFactor := by
    unfold directionFactor
    fun_prop
  have calcLim := tendsto_finsetProd (f:=fun i n=>directionFactor (flippedRate (b (m n)) (y (m n)) i))
    univ (fun i _ => cont.continuousAt.tendsto.comp (coord i))
  refine ⟨g,?_⟩
  have ans := pred.sub calcLim
  rw [sub_self] at ans
  simpa only [m,Function.comp_apply] using ans

theorem uniform_median_profile (b:(n:ℕ)→I→V (Fin n)≃ₗ[F]V (Fin n))
    (D:ℕ→ℕ) (sp:Tendsto (fun n=>(D n:ℝ)/Real.sqrt n) atTop (𝓝 0))
    (inc:∀ᶠ n in atTop,∀ j:Fin n,(univ.filter (fun e:I×Fin n=>b n e.1 (Pi.single j 1) e.2≠0)).card≤D n)
    (disj:∀ᶠ n in atTop,Function.Injective (fun e:I×Fin n=>row (b n e.1) e.2))
    (ε:ℝ) (pos:0<ε) :
    ∀ᶠ n in atTop,∀ (c:I→V (Fin n)) (y:V (Fin n)),
      |medianFraction (b n) c y - ∏ i,directionFactor (flippedRate (b n) y i)|<ε := by
  classical
  by_contra! often
  let pick (n:ℕ) : (I→V (Fin n))×V (Fin n) := if h:∃ q:(I→V (Fin n))×V (Fin n),
      ε≤|medianFraction (b n) q.1 q.2 - ∏ i,directionFactor (flippedRate (b n) q.2 i)|
    then h.choose else (0,0)
  have bound := median_profile b (fun n=>(pick n).1) (fun n=>(pick n).2) D sp inc disj
  have small := (Metric.tendsto_nhds.mp bound) ε pos
  apply often
  filter_upwards [small] with n h
  rintro ⟨c,y,hcy⟩
  have ex : ∃ q:(I→V (Fin n))×V (Fin n), ε≤|medianFraction (b n) q.1 q.2 -
      ∏ i,directionFactor (flippedRate (b n) q.2 i)| := ⟨(c,y),hcy⟩
  have big : ε≤|medianFraction (b n) (pick n).1 (pick n).2 -
      ∏ i,directionFactor (flippedRate (b n) (pick n).2 i)| := by
    simp only [pick,dif_pos ex]; exact ex.choose_spec
  exact (not_lt_of_ge big) (by simpa [Real.dist_eq] using h)
end Green53DirectionalPairs

#print axioms Green53DirectionalPairs.median_profile
#print axioms Green53DirectionalPairs.uniform_median_profile
