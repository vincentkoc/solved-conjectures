import Green51SparseCoverTimeEnvelopes

/-! # Uniform exponential approximation at every prefix length -/

open scoped Pointwise

open Filter Set
open Green51FibreBalance Green51PowerOrbitOptima Green51SparseOrbitCounts Green51CubicStoppingTimes
open scoped Classical Topology

namespace Green51SparseCoverTime

theorem inside_window {x δ d : ℝ} (dx : 0 ≤ x) (pos : 0 < δ) (bad : δ ≤ d)
    (bound : d ≤ min (x^2/(1+x)) (1/(1+x))) : x∈Icc δ (1/δ) := by
  have hd : 0 < 1+x := by linarith
  obtain ⟨lo,hi⟩ := le_min_iff.mp (bad.trans bound)
  refine ⟨lo.trans ?_,(le_div_iff₀ pos).mpr ?_⟩
  · apply (div_le_iff₀ hd).mpr
    nlinarith
  · have := (le_div_iff₀ hd).mp hi
    linarith [mul_comm δ x]

theorem uniform_of_critical (x p : ℕ → ℕ → ℝ) (positive : ∀ i n,0 ≤ x i n)
    (bound : ∀ i n,|p i n-Real.exp (-(x i n))| ≤ min ((x i n)^2/(1+x i n)) (1/(1+x i n)))
    (critical : ∀ (φ n : ℕ → ℕ) (lam : ℝ),StrictMono φ → 0 < lam →
      Tendsto (fun i => x (φ i) (n i)) atTop (𝓝 lam) →
      Tendsto (fun i => p (φ i) (n i)) atTop (𝓝 (Real.exp (-lam)))) {δ : ℝ} (pos : 0 < δ) :
    ∀ᶠ i in atTop,∀ n,|p i n-Real.exp (-(x i n))| < δ := by
  by_contra h
  have often : ∃ᶠ i in atTop,∃ n,δ ≤ |p i n-Real.exp (-(x i n))| := by
    simpa only [not_forall,not_lt] using
      (not_eventually.mp h)
  obtain ⟨φ,strict,fail⟩ := extraction_of_frequently_atTop often
  choose n hn using fail
  have window (i : ℕ) := inside_window (positive (φ i) (n i)) pos (hn i) (bound (φ i) (n i))
  obtain ⟨lam,hL,ψ,inc,hit⟩ := (isCompact_Icc (a:=δ) (b:=1/δ)).tendsto_subseq window
  have physical := critical (φ ∘ ψ) (n ∘ ψ) lam (strict.comp inc) (pos.trans_le hL.1) hit
  have near : Tendsto (fun i => |p (φ (ψ i)) (n (ψ i))-Real.exp (-(x (φ (ψ i)) (n (ψ i))))|)
      atTop (𝓝 0) := by
    have ee := Real.continuous_exp.continuousAt.tendsto.comp hit.neg
    convert (physical.sub ee).abs using 1 <;> first | rfl | simp
  obtain ⟨i,hi⟩ := (near.eventually_lt_const pos).exists
  exact (not_lt_of_ge (hn (ψ i))) hi

universe u

theorem all_prefixes {K : ℕ → Type u} [∀ i,Field (K i)] [∀ i,Fintype (K i)]
    [∀ i,CharP (K i) 2] [∀ i,Algebra F (K i)]
    (m e : ℕ → ℕ) (z : ∀ i,ℕ → K i) (grow : Tendsto m atTop atTop)
    (hm : ∀ i,2 ≤ m i) (dim : ∀ i,Fintype.card (K i)=2^m i)
    (thin : Tendsto (fun i => ((orbit (K i) (2^(e i+m i)-3)).card:ℝ)/Fintype.card (K i))
      atTop (𝓝 0)) {δ : ℝ} (pos : 0 < δ) :
    ∀ᶠ i in atTop,∀ n,|prefixChance (z i) (e i) n - Real.exp (-loadAt (K i) (m i) (e i) n)| < δ := by
  apply uniform_of_critical (fun i n => loadAt (K i) (m i) (e i) n)
    (fun i n => prefixChance (z i) (e i) n) (fun i n => load_nonneg (K:=K i) (m i) (e i) n)
    (fun i n => finite_error (hm i) (dim i) (z i) (e i) n) _ pos
  intro φ n lam inc good scale
  have scaled : Tendsto (fun i => (Fintype.card (K (φ i)):ℝ)*
      (orbit (K (φ i)) (2^(e (φ i)+m (φ i))-3)).card/(2:ℝ)^n i) atTop (𝓝 lam) := by
    simpa only [loadAt,rate,mul_one_div] using scale
  have grow' : Tendsto (m ∘ φ) atTop atTop := grow.comp inc.tendsto_atTop
  have thin' : Tendsto (fun i => ((orbit (K (φ i)) (2^(e (φ i)+m (φ i))-3)).card:ℝ)/
      Fintype.card (K (φ i))) atTop (𝓝 0) := thin.comp inc.tendsto_atTop
  have law := @original_cover_law (fun i => K (φ i)) (fun i => inferInstanceAs (Field (K (φ i))))
    (fun i => inferInstanceAs (Fintype (K (φ i)))) (fun i => inferInstanceAs (CharP (K (φ i)) 2))
    (fun i => inferInstanceAs (Algebra F (K (φ i)))) (m ∘ φ) (e ∘ φ) n (fun i j => z (φ i) j)
    grow' (fun i => hm (φ i)) (fun i => dim (φ i)) thin' lam good scaled
  simpa only [prefixChance,Green51EvenRelationCovers.coverProbability,Function.comp_apply,
    Fintype.card_fun,Fintype.card_fin] using law

end Green51SparseCoverTime

#print axioms Green51SparseCoverTime.inside_window
#print axioms Green51SparseCoverTime.uniform_of_critical
#print axioms Green51SparseCoverTime.all_prefixes
