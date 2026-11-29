import Green33PowerBasisMinimum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.LiminfLimsup

/-! # Convergence from a charged seed transfer

The aspect ratio is fixed first. The seed stage then tends to infinity. This
order of limits makes the exceptional-label cost negligible without choosing a
square root or passing to sparse extension dimensions. -/

namespace Green33PowerTransferLimits

open Filter Topology Green33PowerBasisMinimum

private lemma shift_eventually {P : ℕ → Prop} {n : ℕ} (h : ∀ᶠ m in atTop, P (n+m)) :
    ∀ᶠ N in atTop, P N := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp h
  apply eventually_atTop.mpr
  refine ⟨n+M,?_⟩
  intro N hN
  simpa [Nat.add_sub_of_le (by omega : n ≤ N)] using hM (N-n) (by omega)

/-- Normalize a single transfer by the square-root group size. -/
private lemma scale {a b Q n m j g : ℕ} (hQ : 1 < Q) (hj : j ≤ m)
    (h : a ≤ b*Q^m + Q^(m+j) + b*(g*Q^(m-j))) :
    (a : ℝ)/(Q:ℝ)^(n+m) ≤ (b:ℝ)/(Q:ℝ)^n + (Q:ℝ)^j/(Q:ℝ)^n +
      ((b:ℝ)/(Q:ℝ)^n * g)/(Q:ℝ)^j := by
  have hq : (0:ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  have hpow : (Q:ℝ)^m = (Q:ℝ)^(m-j) * (Q:ℝ)^j := by rw [← pow_add,Nat.sub_add_cancel hj]
  have hc : (a:ℝ) ≤ (b:ℝ)*(Q:ℝ)^m + (Q:ℝ)^(m+j) + (b:ℝ)*((g:ℝ)*(Q:ℝ)^(m-j)) :=
    by exact_mod_cast h
  apply (div_le_iff₀ (pow_pos hq _)).mpr
  apply hc.trans
  rw [pow_add (Q:ℝ) m j,pow_add (Q:ℝ) n m,hpow]
  apply le_of_eq
  field_simp

/-- Every normalized sequence obeying the charged seed inequality has a
finite limit. The parity of the dimension is fixed in the input sequence. -/
theorem converges {a : ℕ → ℝ} {q : ℝ} {g : ℕ} (hq : 1 < q) (ha : ∀ n, 0 ≤ a n)
    (ht : ∀ n, g ≤ n → ∀ j : ℕ, ∀ᶠ N in atTop,
      a N ≤ a n + q^j/q^n + (a n*g)/q^j) : ∃ c : ℝ, Tendsto a atTop (𝓝 c) := by
  let C := a g + q^0/q^g + (a g*g)/q^0
  have hC : ∀ᶠ n in atTop, a n ≤ C := ht g le_rfl 0
  have hup : atTop.IsBoundedUnder (· ≤ ·) a := ⟨C,hC⟩
  have hpos : ∀ᶠ n in atTop, 0 ≤ a n := Eventually.of_forall ha
  have hlo : atTop.IsBoundedUnder (· ≥ ·) a := ⟨0,hpos⟩
  let L := liminf a atTop
  refine ⟨L,tendsto_order.mpr ⟨fun b hb => eventually_lt_of_lt_liminf hb hlo,?_⟩⟩
  intro b hb
  let δ := (b-L)/3
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have dec (c : ℝ) : Tendsto (fun j : ℕ => c/q^j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hq)
  obtain ⟨j,hj⟩ := ((dec (C*g)).eventually_lt_const hδ).exists
  have hnL : ∃ᶠ n in atTop, a n < L+δ :=
    frequently_lt_of_liminf_lt hup.isCobounded_ge (by dsimp [L,δ]; linarith)
  obtain ⟨n,hn,hnC,hnδ,hng⟩ := (hnL.and_eventually
    (hC.and (((dec (q^j)).eventually_lt_const hδ).and (eventually_ge_atTop g)))).exists
  filter_upwards [ht n hng j] with N hN
  have he : (a n*g)/q^j ≤ (C*g)/q^j :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hnC (Nat.cast_nonneg _))
      (pow_nonneg (by linarith : 0 ≤ q) _)
  change C * (g:ℝ) / q^j < δ at hj
  change q^j/q^n < δ at hnδ
  dsimp [δ] at *
  linarith

/-- The common fixed factor may be any finite abelian group, including the
trivial group and one extra copy of the base group. -/
theorem tower_limit (H G : Type*) [AddCommGroup H] [DecidableEq H] [Fintype H]
    [AddCommGroup G] [DecidableEq G] [Fintype G] (hG : 1 < Fintype.card G)
    (d : Bool) (g : ℕ) :
    ∃ c : ℝ, Tendsto (fun n => (minimum (Tower H G n) d g : ℝ)/(Fintype.card G:ℝ)^n)
      atTop (𝓝 c) := by
  apply converges (g := g) (q := (Fintype.card G : ℝ)) (by exact_mod_cast hG)
  · intro n; positivity
  · intro n hn j
    apply shift_eventually (n := n)
    filter_upwards [transfer H G hG d g n j hn,eventually_ge_atTop j] with m hm hj
    exact scale hG hj hm

#print axioms Green33PowerTransferLimits.converges
#print axioms Green33PowerTransferLimits.tower_limit

end Green33PowerTransferLimits
