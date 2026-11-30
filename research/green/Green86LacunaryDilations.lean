import Green86DilationIntervalTransfer
import Green86DilationThresholds
import Green86LacunaryRatioSums

/-! Uniform estimates for the pinned dilation count, including every
positive exponent on sets with a fixed multiplicative gap. -/

namespace Green86LacunaryDilations

open Finset Filter Green86LacunaryGridMoment Green86DilationThresholds Green86OccupancyTails
  Green86DilationGridCoordinates Green86DilationIntervalTransfer Green86LacunaryRatioSums
  Green86OccupancyProduct Green86OccupancyMoment Green86OccupancyBlocks

def overlap (A : Finset ℕ) (L : ℕ) : Prop :=
  ∀ i ∈ A, 1+2*∑ j ∈ later A i, (i:ℝ)/j ≤ L

theorem moment {A : Finset ℕ} (hp : ∀ i∈A, 0 < i) {L : ℕ} (hL : 0 < L)
    (h : overlap A L) (j : ℕ) :
    ∑ x ∈ grid A, weight (family A j) (1/(2*(L:ℝ))) A x ≤ 2*(grid A).card := by
  have pos : (0:ℝ)<L := by exact_mod_cast hL
  apply bounded (B := (L:ℝ)) _ (by positivity) (by field_simp; norm_num)
  · apply (root j).trans
    have p : (1:ℝ)≤L := by exact_mod_cast hL
    simpa using mul_le_mul_of_nonneg_right p (by positivity : (0:ℝ)≤(grid A).card)
  · intro i hi Q hQ
    have rows (l : ℕ) (hl : l∈A) :
        ∑ t ∈ later A l, (l:ℝ)/t ≤ ((L:ℝ)-1)/2 := by linarith [h l hl]
    simpa only [show 1+2*(((L:ℝ)-1)/2)=(L:ℝ) by ring] using child hp rows j i hi Q hQ

/-- Exponential tail on an exact rational mesh for the maximum aligned-cell count. -/
theorem grid_tail {A : Finset ℕ} (hp : ∀ i∈A, 0 < i) {L : ℕ} (hL : 0 < L)
    (h : overlap A L) (s : ℕ) :
    ((grid A).filter (fun x => ∃ j ∈ range A.card, steps L s ≤ load (family A j) A x)).card*
      (2:ℝ)^s ≤ 2*A.card*(grid A).card := by
  have mass := tail (family A) A (grid A) (range A.card) (by positivity : 0≤1/(2*(L:ℝ)))
    (steps L s) (fun j _ => moment hp hL h j)
  rw [card_range] at mass
  exact (mul_le_mul_of_nonneg_left (base hL s) (by positivity)).trans mass

/-- One dilation for all sliding intervals at the original scale `1/|A|`. -/
theorem finite_bound {A : Finset ℕ} (hp : ∀ i∈A, 0 < i) (hne : A.Nonempty)
    {L : ℕ} (hL : 0 < L) (h : overlap A L) :
    ∃ θ : ℝ, ∀ t : ℝ, Green86.numInInterval (integers A) θ t ≤
      2*steps L (Nat.log 2 A.card+2) := by
  let s := Nat.log 2 A.card+2
  have ne : (grid A).Nonempty := ⟨0,mem_range.mpr
    (Nat.mul_pos (card_pos.mpr hne) (common_pos hp))⟩
  obtain ⟨x,hx,ok⟩ := simultaneous (family A) A (grid A) (range A.card)
    (by positivity : 0≤1/(2*(L:ℝ))) (steps L s) ne (by
      rw [card_range]
      exact (log_step A.card).trans_le (base hL s)) (fun j _ => moment hp hL h j)
  exact ⟨parameter A x,fun t => sliding hp hne hx (quotient hp x) t _ (fun j hj => (ok j hj).le)⟩

/-- An integer overlap budget depending only on the separation ratio. -/
noncomputable def budget (r : ℝ) : ℕ := ⌈1+2*(1/(r-1))⌉₊

theorem budget_pos {r : ℝ} (hr : 1 < r) : 0 < budget r :=
  Nat.ceil_pos.mpr (by positivity)

theorem overlap_of_separated {A : Finset ℕ} {r : ℝ} (hr : 1 < r)
    (hp : ∀ i ∈ A, 0 < i) (sep : Separated A r) : overlap A (budget r) := by
  intro i hi
  have v := row hr sep hp i hi
  exact (by linarith : 1+2*∑ j ∈ later A i, (i:ℝ)/j ≤ 1+2*(1/(r-1))).trans (Nat.le_ceil _)

/-- At any fixed lacunarity ratio, every exponent in Green 86 works uniformly. -/
theorem every_exponent {r c : ℝ} (hr : 1 < r) (hc : 0 < c) :
    ∃ n₀ : ℕ, ∀ A : Finset ℕ, n₀ ≤ A.card → (∀ i∈A, 0 < i) → Separated A r →
      ∃ θ : ℝ, ∀ t : ℝ, (Green86.numInInterval (integers A) θ t:ℝ) ≤
        ((integers A).card:ℝ)^c := by
  let L := budget r
  obtain ⟨n₀,hn₀⟩ := Filter.eventually_atTop.mp (eventually_power L hc)
  refine ⟨max 1 n₀,?_⟩
  intro A hA hp space
  have ne : A.Nonempty := card_pos.mp (by omega)
  obtain ⟨θ,est⟩ := finite_bound hp ne (budget_pos hr) (overlap_of_separated hr hp space)
  refine ⟨θ,fun t => ?_⟩
  rw [card_integers]
  exact (by exact_mod_cast est t : (Green86.numInInterval (integers A) θ t:ℝ) ≤
    (2*steps L (Nat.log 2 A.card+2):ℕ)).trans (hn₀ A.card (by omega))

end Green86LacunaryDilations

#print axioms Green86LacunaryDilations.overlap
#print axioms Green86LacunaryDilations.moment
#print axioms Green86LacunaryDilations.grid_tail
#print axioms Green86LacunaryDilations.finite_bound
#print axioms Green86LacunaryDilations.budget
#print axioms Green86LacunaryDilations.budget_pos
#print axioms Green86LacunaryDilations.overlap_of_separated
#print axioms Green86LacunaryDilations.every_exponent
