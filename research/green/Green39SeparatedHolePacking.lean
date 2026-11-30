import Green39PackedDeletionRate

/-! # Exponential decay of the covering probability with separated deleted sites -/

open Finset Filter Real Green39CompositionPolyaStep Green39MatchedGapAvoidance
open Green39HoleGapMarginal Green39PackingRectangleUnion Green39PackedDeletionRate
open Green39DirectedGapMarks Green39IndependentSliceProbability
open scoped Topology Classical Pointwise

namespace Green39SeparatedHolePacking

theorem finite {p k m d s : ℕ} [NeZero p] (large : 2 ≤ k) (fit : k≤p) (small : m<p)
    (room : 2*m≤p-k) (T : Finset (ZMod p)) (b : ℕ → ℕ) (sub : T⊆progression 1 m)
    (order : Monotone b) (inside : b d < m) (holes : ∀ l≤d, (b l : ZMod p)∉T)
    (gaps : ∀ l<d,s≤b (l+1)-b l) :
    chance (fun A : Finset (ZMod p) => A+T=univ) k ≤
      exp (-(cost k (p-k) m s)*(d+1)) := by
  let n := p-k
  let W := layer (Fin k) n
  let i : Fin (k/2) := ⟨0,by omega⟩
  let H := hit (first i) (second i) n m b (d+1)
  have : Nonempty (Fin k) := ⟨first i⟩
  have pop : 0 < (W.card:ℝ) := by exact_mod_cast pos (I:=Fin k) n
  have card := separated_bound (distinct i) room b order d s inside gaps
  rw [Fintype.card_fin] at card
  have contained : H ⊆ W := fun _ h => (criterion.mp h).1
  have cnt : (d+1)*tail k n (m-1) ≤ W.card+d*tail k n (m-1+s) :=
    card.trans (Nat.add_le_add_right (card_le_card contained) _)
  have posB : 0 ≤ oneBound k n m d s := by
    change 0 ≤ 1-_/ (W.card:ℝ)
    apply sub_nonneg.mpr
    rw [div_le_one pop,sub_le_iff_le_add]
    exact_mod_cast cnt
  let v := F k n (m-1)-F k n (m-1+s)
  have bound : oneBound k n m d s ≤ exp (-((d:ℝ)+1)*v) := by
    have he := add_one_le_exp (-((d:ℝ)+1)*v)
    apply le_trans _ he
    dsimp [oneBound,v,F]
    push_cast
    have nz := mul_nonneg (Nat.cast_nonneg (tail k n (m-1+s)) (α:=ℝ)) (inv_nonneg.mpr pop.le)
    dsimp [W] at nz
    simp only [div_eq_mul_inv]
    linarith only [nz]
  have cp := Green39PackingRootedTransfer.cover_upper (show 0<k by omega) fit small room T b sub order inside holes gaps
  refine cp.trans ((pow_le_pow_left₀ posB bound (k/2)).trans_eq ?_)
  rw [←exp_nat_mul]
  congr 1
  dsimp [cost,v,n]
  ring

/-- For any rate strictly below the limiting coefficient, eventually each of the
separated holes contributes that rate to the exponential upper bound. -/
theorem critical (p m d s : ℕ → ℕ) [∀ u,NeZero (p u)] (T : ∀ u,Finset (ZMod (p u)))
    (b : ℕ → ℕ → ℕ) {c a r : ℝ} (grow : Tendsto p atTop atTop)
    (center : Tendsto (fun u => (m u:ℝ)/(p u).sqrt-log ((p u).sqrt)) atTop (𝓝 c))
    (gap : Tendsto (fun u => (s u:ℝ)/(p u).sqrt) atTop (𝓝 a))
    (size : ∀ᶠ u in atTop, 2 ≤ m u)
    (templates : ∀ᶠ u in atTop, T u⊆progression 1 (m u) ∧ Monotone (b u) ∧
      b u (d u) < m u ∧ (∀ l≤d u,(b u l : ZMod (p u))∉T u) ∧
      ∀ l<d u,s u ≤ b u (l+1)-b u l)
    (strict : r < (exp (-c)-exp (-(c+a)))/2) :
    ∀ᶠ u in atTop, chance (fun A : Finset (ZMod (p u)) => A+T u=univ) (p u).sqrt ≤
      exp (-r*((d u:ℝ)+1)) := by
  let k := fun u => (p u).sqrt
  have kg : Tendsto k atTop atTop := Green39AdaptiveAffineHoles.sqrt_top.comp grow
  have sq : ∀ᶠ u in atTop, (k u)^2≤p u ∧ p u<(k u+1)^2 :=
    Eventually.of_forall fun u => ⟨Nat.sqrt_le' _,Nat.lt_succ_sqrt' _⟩
  have limit := cost_limit p k m s kg sq size center gap
  have pos := size.mono fun u hu => (show 0 < m u by omega)
  have room := (Green39SquareSpacingBudget.cost p k m (fun _ => 0) kg sq pos center 2).1
  filter_upwards [limit.eventually_const_lt strict,kg.eventually_ge_atTop 2,room,templates] with u rate ku fit t
  simp only [Nat.add_zero] at fit
  have h := finite ku (Nat.sqrt_le_self _) (show m u<p u by omega) fit.le
    (T u) (b u) t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2
  apply h.trans
  apply exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (neg_le_neg rate.le) (by positivity)

theorem vanishing (p m d s : ℕ → ℕ) [∀ u,NeZero (p u)] (T : ∀ u,Finset (ZMod (p u)))
    (b : ℕ → ℕ → ℕ) {c a : ℝ} (grow : Tendsto p atTop atTop)
    (center : Tendsto (fun u => (m u:ℝ)/(p u).sqrt-log ((p u).sqrt)) atTop (𝓝 c))
    (gap : Tendsto (fun u => (s u:ℝ)/(p u).sqrt) atTop (𝓝 a))
    (size : ∀ᶠ u in atTop, 2 ≤ m u)
    (templates : ∀ᶠ u in atTop, T u⊆progression 1 (m u) ∧ Monotone (b u) ∧
      b u (d u) < m u ∧ (∀ l≤d u,(b u l : ZMod (p u))∉T u) ∧
      ∀ l<d u,s u ≤ b u (l+1)-b u l)
    (positive : 0<a) (many : Tendsto d atTop atTop) :
    Tendsto (fun u => chance (fun A : Finset (ZMod (p u)) => A+T u=univ) (p u).sqrt)
      atTop (𝓝 0) := by
  let r := (exp (-c)-exp (-(c+a)))/4
  have diff : 0 < exp (-c)-exp (-(c+a)) := sub_pos.mpr (exp_lt_exp.mpr (by linarith))
  have rp : 0 < r := by dsimp [r]; linarith
  have bound := critical p m d s T b grow center gap size templates
    (r:=r) (by dsimp [r]; linarith)
  have dt : Tendsto (fun u => (d u:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp many
  have top : Tendsto (fun u => (d u:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun u => by linarith : ∀ u, (d u:ℝ) ≤ (d u:ℝ)+1) dt
  have limit := tendsto_exp_atBot.comp (top.const_mul_atTop_of_neg (neg_neg_of_pos rp))
  refine squeeze_zero' (Eventually.of_forall fun u => ?_) bound limit
  unfold chance
  positivity

#print axioms vanishing

#print axioms finite
#print axioms critical

end Green39SeparatedHolePacking
