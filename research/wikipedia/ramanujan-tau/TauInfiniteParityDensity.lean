import TauFiniteSieveLoss

/-! # Natural density for an arbitrary set of restricted primes -/

open Finset Filter
open scoped Topology
namespace RamanujanTau.ZeroDensity

noncomputable def cut (P : Set ℕ) (K : ℕ) : Finset ℕ := by
  classical exact (range (K+1)).filter (· ∈ P)

@[simp] lemma mem_cut {P : Set ℕ} {K p : ℕ} : p ∈ cut P K ↔ p ≤ K ∧ p ∈ P := by
  classical simp [cut]

lemma cut_mono (P : Set ℕ) {X Y : ℕ} (h : X ≤ Y) : cut P X ⊆ cut P Y :=
  fun _ hx => mem_cut.mpr ⟨(mem_cut.mp hx).1.trans h,(mem_cut.mp hx).2⟩

lemma cut_prime {P : Set ℕ} (hP : ∀ p ∈ P, Nat.Prime p) (K : ℕ) :
    ∀ p ∈ cut P K, Nat.Prime p := fun p hp => hP p (mem_cut.mp hp).2

/-- The finite restriction at X counts exactly all admissible integers up to X. -/
lemma cut_at_cutoff (P : Set ℕ) (X : ℕ) : goodSet (↑(cut P X)) X = goodSet P X := by
  ext n
  constructor
  · intro h
    obtain ⟨hn,hx,he⟩ := mem_goodSet.mp h
    refine mem_goodSet.mpr ⟨hn,hx,fun p hp => ?_⟩
    by_cases hb : p ≤ X
    · exact he p (mem_cut.mpr ⟨hb,hp⟩)
    · have hnd : ¬ p ∣ n := fun hd => hb ((Nat.le_of_dvd hn hd).trans hx)
      simp [Nat.factorization_eq_zero_of_not_dvd hnd]
  · exact fun h => good_anti (fun p hp => (mem_cut.mp hp).2) X h

noncomputable def density (P : Set ℕ) : ℝ := ⨅ K : ℕ, mass (cut P K)

lemma mass_mono {S T : Finset ℕ} (h : S ⊆ T) (hT : ∀ p ∈ T, Nat.Prime p) : mass T ≤ mass S := by
  classical
  have hu : mass (T \ S) ≤ 1 := by
    apply prod_le_one
    · intro p _; unfold factor; positivity
    · intro p _; unfold factor; exact (div_le_one (by positivity)).mpr (by linarith)
  have hs : 0 ≤ mass S := (mass_pos (fun p hp => hT p (h hp))).le
  have hr : mass (T \ S)*mass S = mass T := prod_sdiff h
  rw [← hr]
  simpa using mul_le_mul_of_nonneg_right hu hs

/-- The Euler product always exists as the decreasing limit of finite products. -/
theorem tendsto_mass {P : Set ℕ} (hP : ∀ p ∈ P, Nat.Prime p) :
    Tendsto (fun K => mass (cut P K)) atTop (𝓝 (density P)) := by
  apply tendsto_atTop_ciInf
  · intro X Y h; exact mass_mono (cut_mono P h) (cut_prime hP Y)
  · exact ⟨0,fun _ ⟨K,hK⟩ => hK ▸ (mass_pos (cut_prime hP K)).le⟩

lemma density_bounds {P : Set ℕ} (hP : ∀ p ∈ P, Nat.Prime p) (K : ℕ) :
    0 ≤ density P ∧ density P ≤ mass (cut P K) := by
  have h (k : ℕ) := (mass_pos (cut_prime hP k)).le
  exact ⟨le_ciInf h,ciInf_le ⟨0,fun _ ⟨k,hk⟩ => hk ▸ h k⟩ K⟩

/-- The proportion with even valuations at all primes in P tends to the Euler product.
The proof also covers a vanishing infinite product. -/
theorem density_evenAt {P : Set ℕ} (hP : ∀ p ∈ P, Nat.Prime p) :
    Tendsto (fun X : ℕ => ((goodSet P X).card:ℝ)/X) atTop (𝓝 (density P)) := by
  let d := density P
  have hmass := tendsto_mass hP
  apply tendsto_order.mpr
  constructor
  · intro a ha
    by_cases hd : d = 0
    · have hneg : a < 0 := ha.trans_eq hd
      exact Filter.Eventually.of_forall fun X => hneg.trans_le (by positivity)
    · have hdpos : 0 < d := lt_of_le_of_ne (density_bounds hP 0).1 (Ne.symm hd)
      have hclose : Tendsto (fun K => mass (cut P K) - mass (cut P K)/d + 1) atTop (𝓝 d) := by
        convert (hmass.sub (hmass.div_const d)).add_const 1 using 1
        congr 1
        change d = d - d/d + 1
        rw [div_self hd]; ring
      obtain ⟨K,hK⟩ := ((tendsto_order.mp hclose).1 a ha).exists
      have hp := density_finite (cut P K) (cut_prime hP K)
      have he := (tendsto_order.mp hp).1 (a + mass (cut P K)/d - 1) (by linarith)
      filter_upwards [he,eventually_ge_atTop K,eventually_gt_atTop 0] with X hx hkX hX
      have loss := finite_loss (cut_mono P hkX) (cut_prime hP X) X hX
      rw [cut_at_cutoff] at loss
      have hdiv := div_le_div_of_nonneg_left (mass_pos (cut_prime hP K)).le hdpos (density_bounds hP X).2
      linarith
  · intro b hb
    obtain ⟨K,hK⟩ := ((tendsto_order.mp hmass).2 b hb).exists
    have hp := density_finite (cut P K) (cut_prime hP K)
    filter_upwards [(tendsto_order.mp hp).2 b hK] with X hx
    have hc := card_le_card (good_anti (P := (↑(cut P K))) (Q := P) (fun p hp => (mem_cut.mp hp).2) X)
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)).trans_lt hx

#print axioms RamanujanTau.ZeroDensity.mem_cut
#print axioms RamanujanTau.ZeroDensity.cut_mono
#print axioms RamanujanTau.ZeroDensity.cut_prime
#print axioms RamanujanTau.ZeroDensity.cut_at_cutoff
#print axioms RamanujanTau.ZeroDensity.mass_mono
#print axioms RamanujanTau.ZeroDensity.tendsto_mass
#print axioms RamanujanTau.ZeroDensity.density_bounds
#print axioms RamanujanTau.ZeroDensity.density_evenAt
end RamanujanTau.ZeroDensity
