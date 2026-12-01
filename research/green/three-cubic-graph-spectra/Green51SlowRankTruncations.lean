import Green51ClosedCubicRankSpectrum

/-! # finite rank schedules for every point of the closed spectrum -/

open scoped Pointwise

open Filter
open scoped Topology

namespace Green51TripleCubicSpectra

theorem capacity_schedule (m : ℕ) {a b c : ℕ} (ha : a ≤ m/16) (hb : b ≤ m/16) (hc : c ≤ m/16) :
    (a+b+c+1)/2 ≤ m := by omega

theorem gap_schedule (m R : ℕ → ℕ) (esc : Tendsto m atTop atTop) (small : ∀ n,R n ≤ m n/16) :
    Tendsto (fun n => m n-R n*8) atTop atTop := by
  rw [tendsto_atTop]
  intro a
  filter_upwards [esc.eventually_ge_atTop (2*a)] with n hn
  have := small n
  omega

theorem approximate_weights (m : ℕ → ℕ) (esc : Tendsto m atTop atTop) {x y z : ℝ}
    (hx : x∈Weights) (hy : y∈Weights) (hz : z∈Weights) (tri : MultiplicativeTriangle x y z) :
    ∃ a b c : ℕ → ℕ,(∀ n,a n ≤ m n/16 ∧ b n ≤ m n/16 ∧ c n ≤ m n/16 ∧ Triangle (a n) (b n) (c n)) ∧
      Tendsto (fun n => weight (a n)) atTop (𝓝 x) ∧ Tendsto (fun n => weight (b n)) atTop (𝓝 y) ∧
      Tendsto (fun n => weight (c n)) atTop (𝓝 z) := by
  choose a b c ha hb hc htri ea eb ec using fun n : ℕ => clipped_triangle hx hy hz tri (m n/16)
  have slow : Tendsto (fun n => m n/16) atTop atTop := by
    rw [tendsto_atTop]
    intro j
    filter_upwards [esc.eventually_ge_atTop (16*j)] with n hn
    omega
  have clip (v : ℕ → ℕ) {d : ℝ} (hd : 0 ≤ d) (h : ∀ n,weight (v n)=max d (weight (m n/16))) :
      Tendsto (fun n => weight (v n)) atTop (𝓝 d) := by
    have lim := (tendsto_const_nhds (x := d) (f := (atTop : Filter ℕ))).max (decay.comp slow)
    rw [max_eq_left hd] at lim
    exact lim.congr (fun n => (h n).symm)
  exact ⟨a,b,c,fun n => ⟨ha n,hb n,hc n,htri n⟩,clip a (bounds hx).1 ea,clip b (bounds hy).1 eb,
    clip c (bounds hz).1 ec⟩

end Green51TripleCubicSpectra

#print axioms Green51TripleCubicSpectra.capacity_schedule
#print axioms Green51TripleCubicSpectra.gap_schedule
#print axioms Green51TripleCubicSpectra.approximate_weights
