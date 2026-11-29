import Green51PopularShellTransfer
import Green51BinomialCubeTails
import Green51RadialCriticalDensity

/-! # Uniform loss in trimming cube sets to a central window -/

open scoped Pointwise

namespace Green51PopularLayers

open Finset Real Green50Downsets Green50Sharp Green51SymmetricLayers
open scoped Classical Pointwise

noncomputable def width (n : ℕ) : ℕ := ⌈2 * sqrt ((n:ℝ)*log (n+1))⌉₊

theorem removed_mass {n : ℕ} (w : ℕ) (D : Finset (Cube n)) {t : ℝ} (non : 0 ≤ t) :
    ((D.card:ℝ) - (trim w D).card) * exp (t*w) ≤ 2*(2:ℝ)^n * exp (n*t^2/2) := by
  let L := (range (n+1)).filter (fun i => 2*i+w < n)
  let U := (range (n+1)).filter (fun i => n+w < 2*i)
  have sub : D ⊆ trim w D ∪ radial n L ∪ radial n U := by
    intro x hx
    have dist : (supp x).card ≤ n := by simpa using card_le_univ (supp x)
    have h := mem_range.mpr (Nat.lt_succ_of_le dist)
    by_cases lo : 2*(supp x).card+w < n
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨h,lo⟩⟩))
    by_cases hi : n+w < 2*(supp x).card
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨h,hi⟩⟩)
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx,not_lt.mp lo,not_lt.mp hi⟩))
  have card := (card_le_card sub).trans (card_union_le ..)
  have card' := card_union_le (trim w D) (radial n L)
  have bound : D.card ≤ (trim w D).card +
      (∑ i ∈ L, n.choose i) + ∑ i ∈ U, n.choose i := by
    rw [radial_card] at card
    rw [radial_card] at card'
    unfold totalWeight at card card'
    dsimp only at card card'
    omega
  have real := (Nat.cast_le (α:=ℝ)).mpr bound
  push_cast at real
  have first := lower_tail n w non
  have second := upper_tail n w non
  change (∑ i ∈ L, (n.choose i:ℝ)) * _ ≤ _ at first
  change (∑ i ∈ U, (n.choose i:ℝ)) * _ ≤ _ at second
  have comb : (D.card:ℝ) - (trim w D).card ≤ (∑ i ∈ L, (n.choose i:ℝ)) + ∑ i ∈ U, (n.choose i:ℝ) := by linarith
  have p := mul_le_mul_of_nonneg_right comb (exp_pos (t*w)).le
  linarith

theorem gaussian_trim {n : ℕ} (pos : 0 < n) (D : Finset (Cube n)) :
    (D.dens:ℝ) ≤ ((trim (width n) D).dens:ℝ) + 2/((n:ℝ)+1)^2 := by
  let w := width n
  let t : ℝ := (w:ℝ)/n
  have np : (0:ℝ) < n := by exact_mod_cast pos
  have np1 : (0:ℝ) < n+1 := by positivity
  have logp : 0 ≤ log ((n:ℝ)+1) := log_nonneg (by linarith)
  have sq := Real.sq_sqrt (mul_nonneg np.le logp)
  have ceil : 2*sqrt ((n:ℝ)*log (n+1)) ≤ (w:ℝ) := Nat.le_ceil _
  have sqw : 4*(n:ℝ)*log (n+1) ≤ (w:ℝ)^2 := by
    nlinarith [sq_le_sq' (show -(w:ℝ) ≤ 2*sqrt ((n:ℝ)*log (n+1)) by exact le_trans (neg_nonpos.mpr (Nat.cast_nonneg w)) (by positivity)) ceil]
  have cmp : 2*log ((n:ℝ)+1) ≤ t*w - n*t^2/2 := by
    dsimp [t]
    field_simp
    nlinarith
  have expo : ((n:ℝ)+1)^2 ≤ exp (t*w)/exp (n*t^2/2) := by
    rw [← exp_sub, ← Real.exp_log np1, ← Real.exp_nat_mul]
    simpa only [Nat.cast_ofNat,Real.log_exp] using exp_le_exp.mpr cmp
  have loss := removed_mass w D (t:=t) (by dsimp [t]; positivity)
  let z : ℝ := (D.card:ℝ) - (trim w D).card
  have znon : 0 ≤ z := sub_nonneg.mpr (by exact_mod_cast card_le_card (filter_subset _ D))
  have prod := mul_le_mul_of_nonneg_left ((le_div_iff₀ (exp_pos _)).mp expo) znon
  have clean : z*((n:ℝ)+1)^2 ≤ 2*(2:ℝ)^n := by
    apply le_of_mul_le_mul_right (a:=exp (n*t^2/2)) _ (exp_pos _)
    change z * _ ≤ _ at loss
    linarith
  rw [cube_density,cube_density]
  dsimp [z,w] at clean
  field_simp
  linarith

end Green51PopularLayers

#print axioms Green51PopularLayers.width
#print axioms Green51PopularLayers.removed_mass
#print axioms Green51PopularLayers.gaussian_trim
