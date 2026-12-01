import Green95OptimalCarryRate

/-! An exponential number of full carry vectors is necessary to cover a positive fraction of
base blocks by sums of two consecutive-length palindromes. -/

open Finset Filter Real Green95OptimalCarryRate Green95CarryPathSpectrum
open Green95PrescribedCarryOutputs Green95CarryPathGrowth Green95OneCarryConstruction
open scoped Topology

namespace Green95FullCarryMenuRate

def menu (g n : ℕ) (C : Finset (ℕ → Bool)) : Set ℕ :=
  {x | ∃ c ∈ C, x ∈ outputs g n c}

theorem canonical_subset (g n : ℕ) (C : Finset (ℕ → Bool)) :
    menu g n C ⊆ Green95.sumsOfTwo g := by
  rintro x ⟨_, _, a,b,h,hs⟩
  exact ⟨a,b,h.1.1,h.1.2.1,hs⟩

theorem finite_menu {g : ℕ} (hg : 1 < g) (n : ℕ) (C : Finset (ℕ → Bool)) :
    (menu g (n+1) C).Finite := by
  classical
  have he : menu g (n+1) C = ⋃ c ∈ C, outputs g (n+1) c := by ext; simp [menu]
  rw [he]
  apply Set.Finite.biUnion C.finite_toSet
  exact fun c _ => (Finset.finite_toSet _).subset (contained hg n c)

theorem menu_bound {g : ℕ} (hg : 1 < g) (n : ℕ) (C : Finset (ℕ → Bool)) :
    (menu g (n+1) C).ncard ≤ C.card * maximum g (n+1) := by
  classical
  induction C using Finset.induction_on with
  | empty => simp [menu]
  | insert c C hc ih =>
    have he : menu g (n+1) (insert c C) = outputs g (n+1) c ∪ menu g (n+1) C := by
      ext
      simp [menu]
    rw [he, card_insert_of_notMem hc, Nat.add_mul, Nat.one_mul, add_comm (C.card * maximum g (n+1))]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (fixed_le_max hg n c) ih)

theorem rate_lt_base {g : ℕ} (hg : 1 < g) : rate g < g := by
  have he := eigenvalue (Nat.zero_le g)
  rw [Nat.sub_zero] at he
  have hp := angle_pos g
  have hcos : weight g 1 < weight g 0 := by
    apply strictAntiOn_cos
    · exact ⟨by simp; positivity, by
        have h := angle_identity g
        have hp := angle_pos g
        simp
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) g) hp.le, pi_pos]⟩
    · constructor
      · positivity
      · have h := angle_identity g
        have hp := angle_pos g
        have hh : (1 : ℝ) ≤ g := by exact_mod_cast hg.le
        norm_num
        nlinarith [mul_nonneg (sub_nonneg.mpr hh) hp.le, pi_pos]
    · norm_num
      linarith [angle_pos g]
  have ht : ∑ i ∈ range g, weight g i < ∑ _i ∈ range g, weight g 0 := by
    apply sum_lt_sum
    · exact fun i hi => weight_antitone (Nat.zero_le _) (mem_range.mp hi)
    · exact ⟨1,mem_range.mpr hg,hcos⟩
  rw [he] at ht
  simp only [sum_const, card_range, nsmul_eq_mul] at ht
  exact (mul_lt_mul_iff_left₀ (weight_pos (show 0 < g by omega))).mp ht

theorem menu_cost {g : ℕ} (hg : 1 < g) :
    ∃ K > (0 : ℝ), ∀ n ≥ 5, ∀ (C : Finset (ℕ → Bool)) (δ : ℝ),
      δ * (g : ℝ)^n ≤ (menu g n C).ncard →
        K * δ * ((g : ℝ) / rate g)^n ≤ C.card := by
  obtain ⟨_,_,B,hB,hs⟩ := exponential_bounds hg
  refine ⟨B⁻¹, inv_pos.mpr hB, ?_⟩
  intro n hn C δ hd
  obtain ⟨t,rfl⟩ : ∃ t, n=t+1 := ⟨n-1,by omega⟩
  have h₁ : ((menu g (t+1) C).ncard : ℝ) ≤ C.card * (maximum g (t+1) : ℝ) := by
    exact_mod_cast menu_bound hg t C
  have hh := hd.trans (h₁.trans (mul_le_mul_of_nonneg_left (hs (t+1) hn).2.2 (by positivity)))
  rw [div_pow]
  calc
    _ = (δ * (g : ℝ)^(t+1)) / (B*rate g^(t+1)) := by field_simp
    _ ≤ C.card := (div_le_iff₀ (mul_pos hB (pow_pos (rate_pos g) _))).mpr hh

theorem sparse_menu_density {g : ℕ} (hg : 1 < g) (C : ℕ → Finset (ℕ → Bool))
    {K μ : ℝ} (hμ : 0 ≤ μ) (hr : μ * rate g < g)
    (hC : ∀ᶠ n in atTop, ((C n).card : ℝ) ≤ K*μ^n) :
    Tendsto (fun n : ℕ => ((menu g n (C n)).ncard : ℝ) / (g : ℝ)^n) atTop (𝓝 0) := by
  obtain ⟨_,_,B,hB,hb⟩ := exponential_bounds hg
  have hg' : (0 : ℝ) < g := by positivity
  have hc := tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg (mul_nonneg hμ (rate_pos g).le) hg'.le) ((div_lt_one hg').mpr hr)
  have ht := hc.const_mul (K*B)
  rw [mul_zero] at ht
  apply squeeze_zero' _ _ ht
  · exact Filter.Eventually.of_forall (fun _ => by positivity)
  · filter_upwards [eventually_ge_atTop 5,hC] with n hn hCn
    have hm : ((menu g n (C n)).ncard : ℝ) ≤ ((C n).card : ℝ) * maximum g n := by
      obtain ⟨t,rfl⟩ : ∃ t, n=t+1 := ⟨n-1,by omega⟩
      exact_mod_cast menu_bound hg t (C (t+1))
    have hh := hm.trans (mul_le_mul hCn (hb n hn).2.2 (by positivity) ((Nat.cast_nonneg _).trans hCn))
    rw [div_pow, mul_pow, ← mul_div_assoc, div_le_div_iff_of_pos_right (pow_pos hg' _)]
    convert hh using 1
    ring

theorem subexponential_menu {g : ℕ} (hg : 1 < g) (C : ℕ → Finset (ℕ → Bool))
    (hC : ∀ μ : ℝ, 1 < μ → ∀ᶠ n in atTop, ((C n).card : ℝ) ≤ μ^n) :
    Tendsto (fun n : ℕ => ((menu g n (C n)).ncard : ℝ) / (g : ℝ)^n) atTop (𝓝 0) := by
  have hr := rate_pos g
  have hl : (1:ℝ) < g / rate g := by simpa [lt_div_iff₀ hr] using rate_lt_base hg
  obtain ⟨μ,hm,hμ⟩ := exists_between hl
  apply sparse_menu_density hg C (K := 1) (zero_lt_one.trans hm).le ((lt_div_iff₀ hr).mp hμ)
  simpa using hC μ hm

end Green95FullCarryMenuRate
