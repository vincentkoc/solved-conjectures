import HosoyaRoughGapInterpolation

/-! Quantitative counts of simultaneous rough values in every translated interval. -/
namespace Arxiv.«2211.10788».NeighborRoughGaps
open Finset Filter Real

noncomputable def pairCount (y : ℝ) (a X : ℕ) : ℕ := by
  classical exact ((Ioc a (a+X)).filter (jointlyRough y)).card

private theorem count_blocks {y : ℝ} {G : ℕ}
    (every : ∀ a : ℕ,∃ n∈Ioc a (a+G),jointlyRough y n) (a X : ℕ) :
    X/G ≤ pairCount y a X := by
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
  have sub : (range (X/G)).image F ⊆ (Ioc a (a+X)).filter (jointlyRough y) := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    have bound := Nat.mul_le_mul_right G (Nat.succ_le_iff.mpr (mem_range.mp hi))
    have cap := bound.trans (Nat.div_mul_le_self X G)
    have ⟨lower,upper⟩ := loc i
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,upper.trans (Nat.add_le_add_left cap a)⟩,good _⟩
  simpa only [card_image_of_injective _ strict.injective,card_range,pairCount] using card_le_card sub

/-- One gap length yields a count in every interval, uniformly in its translation and length. -/
theorem paired_rough_count {y : ℕ} (hy : valueLimit 2≤y) :
    ∃ G : ℕ, 0<G ∧ (log (G:ℝ))^2*log (y:ℝ)≤gapConstant*y ∧
      ∀ a X : ℕ, X/G≤pairCount y a X := by
  obtain ⟨G,gp,cost,all⟩ := paired_rough_gap hy
  exact ⟨G,gp,cost,count_blocks all⟩

private theorem count_antitone {u v : ℝ} (le : u≤v) (a X : ℕ) :
    pairCount v a X≤pairCount u a X := by
  classical
  apply card_le_card
  intro n hn
  obtain ⟨mem,div,up,low,both⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨mem,div,le.trans_lt up,le.trans_lt low,le.trans_lt both⟩

/-- A single absolute constant works for every fixed positive loss exponent.
All three least prime factors are controlled on the same indices. -/
theorem paired_rough_windows :
    ∃ c : ℝ, 0<c ∧ ∀ ε : ℝ, 0<ε → ε≤1 → ∀ᶠ X : ℕ in atTop, ∀ a : ℕ,
      ⌊(X:ℝ)^(1-ε)⌋₊ ≤ pairCount (c*ε^2*(log X)^2*log (log X)) a X := by
  have Cpos : 0<gapConstant := by unfold gapConstant;positivity
  let c : ℝ := 1/(2*gapConstant)
  have cp : 0<c := by dsimp [c];positivity
  refine ⟨c,cp,?_⟩
  intro ε ep _
  have slope : 0<c*ε^2 := by positivity
  have grow : Tendsto (fun X : ℕ => log (X:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have iter := tendsto_log_atTop.comp grow
  filter_upwards [grow.eventually_ge_atTop (valueLimit 2:ℝ),
    grow.eventually_ge_atTop (1/(c*ε^2)),iter.eventually_ge_atTop 1,
    eventually_ge_atTop (2:ℕ)] with X xl base large xlarge a
  let L := log (X:ℝ)
  let Z := log L
  let T := c*ε^2*L^2*Z
  let y := ⌈T⌉₊
  have lp : 0<L := log_pos (by exact_mod_cast (by omega : 1<X))
  have zp : 1≤Z := large
  have scale : 1 ≤ (c*ε^2)*L := by
    have := (div_le_iff₀ slope).mp base
    dsimp [L];linarith
  have Tlo : L≤T := by
    dsimp [T]
    nlinarith only [mul_le_mul_of_nonneg_right scale lp.le,
      mul_le_mul_of_nonneg_left zp (show 0≤c*ε^2*L^2 by positivity)]
  have Tbound : T≤(y:ℝ) := Nat.le_ceil T
  have ylarge : valueLimit 2≤y := by exact_mod_cast xl.trans (Tlo.trans Tbound)
  have logy : Z ≤ log (y:ℝ) := log_le_log lp (Tlo.trans Tbound)
  have Ty : 1≤T := by
    have zl : Z≤L := (log_le_sub_one_of_pos lp).trans (by linarith)
    linarith
  have cap : (y:ℝ)≤2*T := by
    have e := Nat.ceil_lt_add_one (by linarith : 0≤T)
    dsimp [y];linarith
  obtain ⟨G,gp,cost,counts⟩ := paired_rough_count ylarge
  have cost' : (log (G:ℝ))^2 ≤ (ε*L)^2 := by
    apply le_of_mul_le_mul_right (a:=log (y:ℝ)) _ (by linarith)
    calc
      _ ≤ gapConstant*(y:ℝ) := cost
      _ ≤ gapConstant*(2*T) := mul_le_mul_of_nonneg_left cap Cpos.le
      _ = (ε*L)^2*Z := by dsimp [T,c];field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left logy (sq_nonneg _)
  have logG := (sq_le_sq₀ (log_nonneg (by exact_mod_cast gp)) (mul_nonneg ep.le lp.le)).mp cost'
  have xpos : 0<(X:ℝ) := by exact_mod_cast (by omega : 0<X)
  have Gpos : 0<(G:ℝ) := by exact_mod_cast gp
  have powG : (G:ℝ)≤(X:ℝ)^ε := by
    rw [←log_le_log_iff Gpos (rpow_pos_of_pos xpos ε),log_rpow xpos]
    exact logG
  have count : ⌊(X:ℝ)^(1-ε)⌋₊ ≤ X/G := by
    rw [rpow_sub xpos,rpow_one]
    have e := div_le_div_of_nonneg_left xpos.le Gpos powG
    simpa only [Nat.floor_div_natCast,Nat.floor_natCast] using Nat.floor_le_floor e
  exact count.trans ((counts a X).trans (count_antitone Tbound a X))

#print axioms paired_rough_count
#print axioms paired_rough_windows
end Arxiv.«2211.10788».NeighborRoughGaps
