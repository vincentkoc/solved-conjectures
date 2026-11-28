import ThetaHorizontalBlockMoment

/-! A common denominator for a signed relation between reciprocals. -/
namespace Arxiv.«2501.03234».ThetaReciprocalTupleLcm
open Finset
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def omitProd (f : ι → ℕ) (i : ι) := ∏ j∈univ.erase i,f j
def level (f : ι → ℕ) := univ.lcm f

theorem clear {f : ι → ℕ} (hf : ∀ i,0<f i) {σ : ι → ℤ}
    (h : ∑ i,(σ i:ℚ)/(f i:ℚ)=0) : ∑ i,σ i*(omitProd f i:ℤ)=0 := by
  let P := ∏ i,f i
  have he (i : ι) : omitProd f i*f i=P := prod_erase_mul _ _ (mem_univ i)
  have hr (i : ι) : (σ i:ℚ)/(f i:ℚ)*(P:ℚ)=(σ i:ℚ)*(omitProd f i:ℚ) := by
    rw [←he i,Nat.cast_mul]
    field_simp [(show (f i:ℚ)≠0 by exact_mod_cast (hf i).ne')]
  have hh := congrArg (fun a : ℚ => a*(P:ℚ)) h
  change (∑ i,(σ i:ℚ)/(f i:ℚ))*(P:ℚ)=0*(P:ℚ) at hh
  simp only [sum_mul,hr,zero_mul] at hh
  exact_mod_cast hh

theorem diagonal {f : ι → ℕ} (hf : ∀ i,0<f i) {σ : ι → ℤ}
    (hσ : ∀ i,σ i=1 ∨ σ i = -1) (h : ∑ i,(σ i:ℚ)/(f i:ℚ)=0)
    (i : ι) : f i∣omitProd f i := by
  have H := clear hf h
  have HD : (f i:ℤ)∣∑ j∈univ.erase i,σ j*(omitProd f j:ℤ) := by
    apply Finset.dvd_sum
    intro j hj
    have hd : f i∣omitProd f j := dvd_prod_of_mem _ (mem_erase.mpr ⟨(mem_erase.mp hj).1.symm,mem_univ _⟩)
    exact dvd_mul_of_dvd_right (by exact_mod_cast hd) _
  rw [←sum_erase_add _ _ (mem_univ i)] at H
  have hi : (f i:ℤ)∣σ i*(omitProd f i:ℤ) := by
    rw [show σ i*(omitProd f i:ℤ)=-(∑ j∈univ.erase i,σ j*(omitProd f j:ℤ)) by linarith only [H]]
    exact dvd_neg.mpr HD
  have hi₀ : (f i:ℤ)∣(omitProd f i:ℤ) := by
    rcases hσ i with e|e <;> rw [e] at hi <;> simpa using hi
  exact_mod_cast hi₀

theorem pair_product {f : ι → ℕ} (hdiag : ∀ i,f i∣omitProd f i) (i j : ι) :
    f i*f j∣∏ t,f t := by
  have h : f i∣omitProd f j := by
    by_cases hij : i=j
    · simpa [hij] using hdiag j
    · exact dvd_prod_of_mem _ (mem_erase.mpr ⟨hij,mem_univ _⟩)
  rw [←prod_erase_mul _ f (mem_univ j)]
  exact Nat.mul_dvd_mul h (dvd_refl (f j))

omit [DecidableEq ι] in
theorem lift_lcm {f : ι → ℕ} {b P : ℕ} (hb : 0<b) (hP : b∣P)
    (h : ∀ i,b*f i∣P) : b*level f∣P := by
  obtain ⟨t,rfl⟩ := hP
  rw [Nat.mul_dvd_mul_iff_left hb]
  apply Finset.lcm_dvd
  intro i _
  exact (Nat.mul_dvd_mul_iff_left hb).mp (h i)

theorem square_dvd {f : ι → ℕ} (hf : ∀ i,0<f i) {σ : ι → ℤ}
    (hσ : ∀ i,σ i=1 ∨ σ i = -1) (h : ∑ i,(σ i:ℚ)/(f i:ℚ)=0) :
    (level f)^2∣∏ t,f t := by
  have hd := diagonal hf hσ h
  have each (i : ι) : f i∣∏ t,f t := dvd_prod_of_mem _ (mem_univ i)
  have hpos : 0<level f := Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr (fun j _ => (hf j).ne'))
  rw [pow_two]
  apply lift_lcm hpos (lcm_dvd (fun i _ => each i))
  intro i
  rw [Nat.mul_comm]
  exact lift_lcm (hf i) (each i) (pair_product hd i)

#print axioms diagonal
#print axioms square_dvd
end
end Arxiv.«2501.03234».ThetaReciprocalTupleLcm
