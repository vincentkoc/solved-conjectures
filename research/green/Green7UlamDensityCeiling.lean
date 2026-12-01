import Green7UlamIntervalCounts

/-! The uniform interval inequality and the ordinary upper density of the canonical Ulam sequence. -/

namespace Green7UlamDensityCeiling

open Erdos342 Green7UlamIntervalCounts Green7WindowCertificate Filter
open scoped Topology

noncomputable def intervalCount (S : Set ℕ) (n l : ℕ) : ℕ := by
  classical
  exact ((Finset.Ico n (n+l)).filter (fun i ↦ i∈S)).card

theorem count_eq_mass {S : Set ℕ} (w : ℕ → Bool) (hw : ∀ i, w i=true ↔ i∈S) (n l : ℕ) :
    intervalCount S n l = mass w n l := by
  classical
  induction l generalizing n with
  | zero => simp [intervalCount,mass]
  | succ l ih =>
    have split : Finset.Ico n (n+(l+1)) = insert n (Finset.Ico (n+1) ((n+1)+l)) := by
      ext i
      simp only [Finset.mem_Ico,Finset.mem_insert]
      omega
    unfold intervalCount
    rw [split,Finset.filter_insert]
    change _ = (if w n then 1 else 0)+mass w (n+1) l
    rw [← ih]
    unfold intervalCount
    by_cases h : n∈S
    · simp [h,(hw n).mpr h,Nat.add_comm]
    · have hf : w n=false := Bool.eq_false_iff.mpr (fun e ↦ h ((hw n).mp e))
      simp [h,hf]

theorem finite_bound {a : ℕ → ℕ} (ha : IsUlamSequence a) (n l : ℕ) :
    4*intervalCount (Set.range a) n l ≤ l+22 := by
  classical
  let w := fun i ↦ decide (i∈Set.range a)
  have hw : ∀ i, w i=true ↔ i∈Set.range a := fun _ ↦ decide_eq_true_iff
  rw [count_eq_mass w hw]
  exact every_interval ha w hw n l

theorem finite_bound_late {a : ℕ → ℕ} (ha : IsUlamSequence a) {n : ℕ} (hn : 114<n) (l : ℕ) :
    4*intervalCount (Set.range a) n l ≤ l+15 := by
  classical
  let w := fun i ↦ decide (i∈Set.range a)
  have hw : ∀ i, w i=true ↔ i∈Set.range a := fun _ ↦ decide_eq_true_iff
  rw [count_eq_mass w hw]
  exact late_bound ha w hw hn l

theorem intercept_iff {a : ℕ → ℕ} (ha : IsUlamSequence a) (B : ℕ) :
    (∀ n l : ℕ, 4*intervalCount (Set.range a) n l ≤ l+B) ↔ 22≤B := by
  classical
  let w := fun i ↦ decide (i∈Set.range a)
  have hw : ∀ i, w i=true ↔ i∈Set.range a := fun _ ↦ decide_eq_true_iff
  simp only [count_eq_mass w hw]
  exact sharp_intercept ha w hw B

theorem prefix_density (S : Set ℕ) (n : ℕ) :
    S.partialDensity Set.univ n = (intervalCount S 0 n : ℝ)/n := by
  classical
  have hs : S ∩ Set.Iio n = ((Finset.Ico 0 (0+n)).filter (fun i ↦ i∈S) : Finset ℕ) := by
    ext i
    simp [and_comm]
  have hn : Set.Iio n = (Finset.range n : Set ℕ) := by ext i; simp
  simp only [Set.partialDensity,Set.inter_univ,Set.univ_inter]
  rw [hs,hn]
  simp only [Set.ncard_coe_finset,Finset.card_range,intervalCount]

theorem upper_density_le_quarter {a : ℕ → ℕ} (ha : IsUlamSequence a) :
    Set.upperDensity (Set.range a) ≤ (1:ℝ)/4 := by
  let S := Set.range a
  have tend : Tendsto (fun n : ℕ ↦ (1:ℝ)/4+(22/4:ℝ)/n) atTop (𝓝 (1/4)) := by
    simpa only [add_zero] using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (22/4:ℝ))
  have le : (fun n : ℕ ↦ S.partialDensity Set.univ n) ≤ᶠ[atTop] (fun n : ℕ ↦ (1:ℝ)/4+(22/4:ℝ)/n) := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    rw [prefix_density]
    have pn : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have b : (4:ℝ)*(intervalCount S 0 n:ℝ) ≤ n+22 := by exact_mod_cast finite_bound ha 0 n
    field_simp
    linarith
  unfold Set.upperDensity
  rw [← tend.limsup_eq]
  exact limsup_le_limsup le (isCoboundedUnder_le_of_le atTop (x:=0) (fun n ↦ by rw [prefix_density]; positivity))
    tend.isBoundedUnder_le

end Green7UlamDensityCeiling
