import EmirpDigitTieTriangles

/-! For primes with the same permitted first and last digit, the two orientations have equal mass. -/
namespace Emirp.Orientation
open Finset Filter Real
open scoped Topology

private theorem choose_real (n : ℕ) : 2*(n.choose 2:ℝ)=(n:ℝ)*(n-1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have step : (n+1).choose 2=n+n.choose 2 := by
      simpa only [Nat.choose_one_right] using Nat.choose_succ_succ n 1
    rw [step,Nat.cast_add,Nat.cast_succ]
    linarith

private theorem triangle_constant :
    Tendsto (fun r : ℕ => ((10^r:ℕ).choose 2:ℝ)/(4*(10^r:ℕ)^2))
      atTop (𝓝 (1/8:ℝ)) := by
  have grow : Tendsto (fun r : ℕ => ((10^r:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1<(10:ℕ)))
  have van := (tendsto_const_nhds (x:=(1/8:ℝ))).div_atTop grow
  have lim := (tendsto_const_nhds (x:=(1/8:ℝ))).sub van
  rw [sub_zero] at lim
  apply lim.congr'
  filter_upwards with r
  have h := choose_real (10^r)
  change (1/8:ℝ)-(1/8)/((10^r:ℕ):ℝ)=_
  have nz : ((10^r:ℕ):ℝ)≠0 := by positivity
  field_simp
  nlinarith

private theorem tie_lower (ap : ProgressionCounts) (up : Bool) {b : ℕ}
    (pos : 0<b) (bd : b<10) (unit : b.Coprime 10) {L : ℝ} (lt : L<1/8) :
    ∀ᶠ k : ℕ in atTop, L<(row (side up b) b k:ℝ)*weight k := by
  obtain ⟨r,good⟩ := ((tendsto_order.mp triangle_constant).1 L lt).exists
  let S := triangle (10^r) up
  have ins : ∀ z∈S,z.1<10^r ∧ z.2<10^r := by
    intro z hz
    obtain ⟨i,j⟩ := mem_product.mp (mem_filter.mp hz).1
    exact ⟨mem_range.mp i,mem_range.mp j⟩
  have lim := box_mass ap S (b:=b) (d:=b) pos bd bd unit ins
  have cmp : L<(S.card:ℝ)/(4*(10^r:ℕ)^2) := by simpa only [S,triangle_card] using good
  have eventually := (tendsto_order.mp lim).1 L cmp
  obtain ⟨H,all⟩ := eventually_atTop.mp eventually
  refine eventually_atTop.mpr ⟨r+H,fun k hk => ?_⟩
  let h := k-r
  have eq : k=r+h := by dsimp [h]; omega
  have h1 := all h (by dsimp [h]; omega)
  have le := triangle_le b r h up pos bd
  rw [eq]
  exact h1.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast le) (by unfold weight; positivity))

private theorem side_sum (up : Bool) (b k : ℕ) :
    row (side up b) b k + row (side (!up) b) b k ≤ row (fun n => n%10=b) b k := by
  classical
  let A := Ico (b*10^k) ((b+1)*10^k)
  let E (u : Bool) := A.filter fun n => n.Prime ∧ side u b n
  have dis : Disjoint (E up) (E (!up)) := by
    apply disjoint_left.mpr
    intro n hn hm
    have h := (mem_filter.mp hn).2.2.2
    have m := (mem_filter.mp hm).2.2.2
    cases up <;> simp at h m <;> omega
  have inc : E up ∪ E (!up) ⊆ A.filter fun n => n.Prime ∧ n%10=b := by
    intro n h
    rcases mem_union.mp h with h|h <;> obtain ⟨a,p,d,_⟩ := mem_filter.mp h <;>
      exact mem_filter.mpr ⟨a,p,d⟩
  have count := card_le_card inc
  rw [card_union_of_disjoint dis] at count

  have rc (P : ℕ → Prop) [DecidablePred P] : row P b k = (A.filter (fun n => n.Prime ∧ P n)).card := by
    unfold row block
    apply congrArg Finset.card
    ext n
    simp [A]
  rw [rc,rc,rc]
  exact count

theorem tie_limit (ap : ProgressionCounts) (up : Bool) {b : ℕ}
    (pos : 0<b) (bd : b<10) (unit : b.Coprime 10) :
    Tendsto (fun k : ℕ => (row (side up b) b k:ℝ)*weight k) atTop (𝓝 (1/8:ℝ)) := by
  have counts := ap 10 b (by decide) bd unit
  have lim := (scaled_block counts (a:=b) (b:=b+1) pos (Nat.le_succ b)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1<(10:ℕ)))
  have allP : Tendsto (fun k : ℕ => (row (fun n => n%10=b) b k:ℝ)*weight k)
      atTop (𝓝 (1/4:ℝ)) := by
    simpa only [row,weight,mul_div_assoc,Function.comp_def,Nat.cast_add,Nat.cast_one,add_sub_cancel_left,
      one_mul,show Nat.totient 10=4 by decide,Nat.cast_ofNat] using lim
  refine tendsto_order.mpr ⟨fun L lt => tie_lower ap up pos bd unit lt,fun U upper => ?_⟩
  let δ : ℝ := (U-1/8)/3
  have pd : 0<δ := by dsimp [δ]; linarith
  filter_upwards [(tendsto_order.mp allP).2 (1/4+δ) (by linarith),
    tie_lower ap (!up) pos bd unit (L:=1/8-δ) (by linarith)] with k total other
  have le : (row (side up b) b k:ℝ)+row (side (!up) b) b k≤row (fun n => n%10=b) b k := by
    exact_mod_cast side_sum up b k
  have cross := mul_le_mul_of_nonneg_right le (show 0≤weight k by unfold weight; positivity)
  rw [add_mul] at cross
  dsimp [δ] at *
  linarith

#print axioms Emirp.Orientation.tie_limit

end Emirp.Orientation
