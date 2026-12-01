import Green51CubicExpectedCoverTime

/-! # the distribution of the first cover in growing fields of each parity -/

open scoped Pointwise

open Filter Module Green51FibreBalance Green51EvenRelationCovers Green51PowerOrbitOptima
open Green51CubicMatrixProfile Green51ConditionalPlaneRanks
open scoped Topology Classical

namespace Green51CubicStoppingTimes

universe u
variable {K : ℕ → Type u} [∀ i, Field (K i)] [∀ i, CharP (K i) 2] [∀ i, Algebra F (K i)]
  [∀ i, Fintype (K i)] {m e : ℕ → ℕ}

theorem offset_limit (d h : ℕ) (phase : Prop) [Decidable phase] (par : ∀ i, Even (m i) ↔ phase)
    (grow : Tendsto m atTop atTop) (dim : ∀ i, finrank F (K i)=m i) (z : ∀ i,ℕ → K i)
    (full : ∀ i, ∀ s : K i,s≠0 ↔ s∈orbit (K i) (2^(e i+m i)-3)) :
    Tendsto (fun i => prefixChance (z i) (e i) (m i+(h+(m i-d)))) atTop
      (𝓝 (if phase then criticalMass d h else (if h < d then 0 else rankLimit (h-d)))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  have shift : Tendsto (fun i => m i-d) atTop atTop := (tendsto_sub_atTop_nat d).comp grow
  filter_upwards [shift.eventually (critical_profile.{u} d h pos),grow.eventually (eventually_ge_atTop d)]
    with i base room
  have meq : d+(m i-d)=m i := by omega
  have dims : finrank F (K i)=d+(m i-d) := (dim i).trans meq.symm
  have orbit' : ∀ s : K i,s≠0 ↔ s∈orbit (K i) (2^(e i+(d+(m i-d)))-3) := by rw [meq];exact full i
  have both := base (K i) dims (fun j => z i (j:ℕ)) (e i) orbit'
  change (Even (d+(m i-d)) → |prefixChance (z i) (e i) (d+(m i-d)+(h+(m i-d)))-criticalMass d h| < ε) ∧
    (Odd (d+(m i-d)) → |prefixChance (z i) (e i) (d+(m i-d)+(h+(m i-d)))-(if h < d then 0 else rankLimit (h-d))| < ε) at both
  rw [meq] at both
  rw [Real.dist_eq]
  by_cases hp : phase
  · rw [if_pos hp]
    exact both.1 ((par i).mpr hp)
  · rw [if_neg hp]
    exact both.2 (Nat.not_even_iff_odd.mp (fun he => hp ((par i).mp he)))

theorem upper_limit (b : ℕ) (phase : Prop) [Decidable phase] (par : ∀ i, Even (m i) ↔ phase)
    (grow : Tendsto m atTop atTop) (dim : ∀ i, finrank F (K i)=m i) (z : ∀ i,ℕ → K i)
    (full : ∀ i, ∀ s : K i,s≠0 ↔ s∈orbit (K i) (2^(e i+m i)-3)) :
    Tendsto (fun i => upperTail (z i) (e i) (m i) b) atTop
      (𝓝 (1-(if phase then criticalMass 0 b else rankLimit b))) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub (offset_limit 0 b phase par grow dim z full)
  simp only [Nat.sub_zero,Nat.not_lt_zero,if_false] at h
  exact h.congr (fun i => by dsimp [upperTail];rw [show m i+(b+m i)=2*m i+b by omega])

theorem lower_limit (b : ℕ) (phase : Prop) [Decidable phase] (par : ∀ i, Even (m i) ↔ phase)
    (grow : Tendsto m atTop atTop) (dim : ∀ i, finrank F (K i)=m i) (z : ∀ i,ℕ → K i)
    (full : ∀ i, ∀ s : K i,s≠0 ↔ s∈orbit (K i) (2^(e i+m i)-3)) :
    Tendsto (fun i => lowerTail (z i) (e i) (m i) b) atTop
      (𝓝 (if phase then criticalMass (b+1) 0 else 0)) := by
  have h := offset_limit (b+1) 0 phase par grow dim z full
  simp only [Nat.zero_add,Nat.zero_lt_succ,if_true] at h
  apply h.congr'
  filter_upwards [grow.eventually (eventually_ge_atTop (b+1))] with i hi
  simp only [lowerTail,if_pos (show b < 2*m i by omega)]
  rw [show m i+(m i-(b+1))=2*m i-1-b by omega]

end Green51CubicStoppingTimes

#print axioms Green51CubicStoppingTimes.offset_limit
#print axioms Green51CubicStoppingTimes.upper_limit
#print axioms Green51CubicStoppingTimes.lower_limit
