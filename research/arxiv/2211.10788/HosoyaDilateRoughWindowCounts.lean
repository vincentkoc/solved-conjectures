import HosoyaDilateRoughTradeoff

/-! Growing multiplicative patterns of rough Hosoya neighbors in every translated window. -/
namespace Arxiv.«2211.10788».RoughMultiples
open Finset Filter Real NeighborRoughGaps

noncomputable def count (y : ℝ) (H a X : ℕ) : ℕ := by
  classical exact ((Ioc a (a+X)).filter (pattern y H)).card

private theorem tile {P : ℕ→Prop} [DecidablePred P] {G : ℕ}
    (every : ∀ a : ℕ,∃ n∈Ioc a (a+G),P n) (a X : ℕ) :
    X/G ≤ ((Ioc a (a+X)).filter P).card := by
  classical
  choose f mem good using every
  let F (i : ℕ) := f (a+i*G)
  have loc (i : ℕ) : a+i*G<F i ∧ F i≤a+(i+1)*G := by
    have ⟨lo,hi⟩ := mem_Ioc.mp (mem (a+i*G))
    refine ⟨lo,?_⟩
    dsimp [F];rw [Nat.add_mul,Nat.one_mul];omega
  have strict : StrictMono F := by
    intro i j ij
    have bound := Nat.mul_le_mul_right G (Nat.succ_le_iff.mpr ij)
    exact lt_of_le_of_lt ((loc i).2.trans (Nat.add_le_add_left bound a)) (loc j).1
  have sub : (range (X/G)).image F ⊆ (Ioc a (a+X)).filter P := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    have bound := Nat.mul_le_mul_right G (Nat.succ_le_iff.mpr (mem_range.mp hi))
    have cap := bound.trans (Nat.div_mul_le_self X G)
    have ⟨lower,upper⟩ := loc i
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,upper.trans (Nat.add_le_add_left cap a)⟩,good _⟩
  simpa only [card_image_of_injective _ strict.injective,card_range] using card_le_card sub

/-- At the same base index n, both diagonals and their product are rough at k n for
every 1 ≤ k ≤ H. The threshold is uniform across the full allowed range of H. -/
theorem growing_patterns :
    ∃ w c : ℝ, 0<w ∧ 0<c ∧ ∀ ε : ℝ, 0<ε → ε≤1 → ∀ᶠ X : ℕ in atTop,
      ∀ a H : ℕ, 0<H → (H:ℝ)≤w*sqrt (ε*log X) →
        ⌊(X:ℝ)^(1-ε)⌋₊ ≤ count (c*ε^2*(log X)^2*log (log X)/H) H a X := by
  classical
  obtain ⟨w,c,wp,cp,budget⟩ := budget_tradeoff
  refine ⟨w,c/2,wp,by positivity,?_⟩
  intro ε ep _
  have grow : Tendsto (fun X : ℕ => log (X:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have iter := tendsto_log_atTop.comp grow
  filter_upwards [grow.eventually_ge_atTop (scaleCost*(scaleBase:ℝ)^2/ε),
    iter.eventually_ge_atTop (-2*log ε),eventually_ge_atTop (2:ℕ)] with X xl far Xp a H Hp width
  let L := log (X:ℝ)
  let x := ε*L
  have Lp : 0<L := log_pos (by exact_mod_cast (by omega : 1<X))
  have xp : 0<x := mul_pos ep Lp
  have xl' : scaleCost*(scaleBase:ℝ)^2≤x := by
    exact (div_le_iff₀ ep).mp xl |>.trans_eq (mul_comm L ε)
  obtain ⟨h,hh,gap,trade⟩ := budget x xl'
  obtain ⟨band,cut⟩ := trade H Hp width
  let G := gapLength (2*h)
  let y := c/2*ε^2*L^2*log L/H
  have phase : log L≤2*log x := by
    rw [show x=ε*L from rfl,log_mul ep.ne' Lp.ne']
    change -2*log ε≤log L at far
    linarith
  have reach : y<(limit h H:ℝ) := by
    apply lt_of_le_of_lt _ cut
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have v := mul_le_mul_of_nonneg_left phase (by positivity : 0≤(c/2)*x^2)
    dsimp [x] at v ⊢
    nlinarith only [v]
  have all (a : ℕ) := dyadic_block hh Hp band reach a
  have count' := tile (G:=G) all a X
  have GP : 0<(G:ℝ) := by exact_mod_cast gap_length_pos (2*h)
  have XP : 0<(X:ℝ) := by exact_mod_cast (by omega : 0<X)
  have logG : (G:ℝ)≤(X:ℝ)^ε := by
    rw [←log_le_log_iff GP (rpow_pos_of_pos XP ε),log_rpow XP];exact gap
  have density : ⌊(X:ℝ)^(1-ε)⌋₊≤X/G := by
    rw [rpow_sub XP,rpow_one]
    have v := div_le_div_of_nonneg_left XP.le GP logG
    simpa only [Nat.floor_div_natCast,Nat.floor_natCast] using Nat.floor_le_floor v
  exact density.trans count'

#print axioms growing_patterns
end Arxiv.«2211.10788».RoughMultiples
