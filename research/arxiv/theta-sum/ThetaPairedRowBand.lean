import ThetaPairedHardyApproximation
import ThetaRowVariationLower

/-! The common finite main term and the absolute error on a band of paired Hardy rows. -/
noncomputable section
open Finset Real
namespace Arxiv.«2501.03234».ThetaPairedRowBand
open ThetaPairedHardyApproximation ThetaRowLabelPacking ThetaOddTotientMass

def band (K M s : ℕ) : Finset Key :=
  (denoms K).sigma fun b => residues b s ×ˢ Ico M K

def mainTerm (p K M : ℕ) : ℝ :=
  (p/4 : ℝ)*(∑ b ∈ denoms K, phiWeight b)*(∑ n ∈ Ico M K, 1/(n : ℝ))

lemma in_keys {K M s : ℕ} {z : Key} (h : z ∈ band K M s) :
    z ∈ keys K s ∧ M ≤ z.2.2 := by
  obtain ⟨b,j,n⟩ := z
  obtain ⟨hb,hj,hn⟩ := (show b ∈ denoms K ∧ j ∈ residues b s ∧ n ∈ Ico M K by simpa [band] using h)
  exact ⟨by simpa [keys] using And.intro hb (And.intro hj (mem_Ico.mp hn).2), (mem_Ico.mp hn).1⟩

theorem model_sum {p K M s : ℕ} (hs : s ≤ 1) :
    ∑ z ∈ band K M s, model p z.1 z.2.2 = mainTerm p K M := by
  unfold band mainTerm
  rw [sum_sigma, Finset.mul_sum (denoms K) _ _, sum_mul]
  apply sum_congr rfl
  intro b hb
  obtain ⟨hr,ho⟩ := mem_filter.mp hb
  have hb₃ := (mem_Icc.mp hr).1
  have he : 2*((residues b s).card : ℝ)=b.totient := by exact_mod_cast class_card hb₃ ho hs
  rw [sum_product]
  simp only [sum_const,nsmul_eq_mul]
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro n _
  unfold model phiWeight
  rw [← he]
  ring_nf

lemma card_bound (K M s : ℕ) : (band K M s).card ≤ K^3 := by
  have hc : (denoms K).card ≤ K := by
    apply (card_le_card (filter_subset _ _)).trans
    simp
  have hJ {b : ℕ} : (residues b s).card ≤ b := by
    simpa [residues] using (card_le_card (filter_subset (fun j => j.Coprime b ∧ j%2=s) (range b)))
  calc
    _ = ∑ b ∈ denoms K, (residues b s).card*(Ico M K).card := by simp [band]
    _ ≤ ∑ _b ∈ denoms K, K*K := by
      apply sum_le_sum
      intro b hb
      have h := (mem_Icc.mp (mem_filter.mp hb).1).2
      exact Nat.mul_le_mul (hJ.trans h) (by simp)
    _ = (denoms K).card*(K*K) := by simp
    _ ≤ K^3 := by simpa [pow_succ,mul_assoc] using Nat.mul_le_mul_right (K*K) hc

lemma harmonic_bound {K : ℕ} {a : Finset ℕ} (ha : a ⊆ Icc 1 K) :
    ∑ n ∈ a, 1/(n : ℝ) ≤ (harmonic K : ℝ) := by
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div]
  exact sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ => by positivity)

theorem main_bounds {p K M : ℕ} (hM : 0<M) : 0 ≤ mainTerm p K M ∧
    mainTerm p K M ≤ (p : ℝ)/4*(harmonic K : ℝ)^2 := by
  have hphi : ∑ b ∈ denoms K, phiWeight b ≤ (harmonic K : ℝ) := by
    refine (le_trans (b:=∑ b ∈ denoms K, 1/(b : ℝ)) (sum_le_sum ?_) (harmonic_bound ?_))
    · intro b hb
      obtain ⟨hc,_⟩ := mem_filter.mp hb
      have hpos : (0 : ℝ)<b := Nat.cast_pos.mpr (by have := (mem_Icc.mp hc).1; omega)
      have h : (b.totient : ℝ) ≤ b := by exact_mod_cast Nat.totient_le b
      unfold phiWeight
      field_simp
      exact h
    · intro b hb
      have h := mem_Icc.mp (mem_filter.mp hb).1
      exact mem_Icc.mpr ⟨by omega,h.2⟩
  have hn : ∑ n ∈ Ico M K, 1/(n : ℝ) ≤ (harmonic K : ℝ) := harmonic_bound (by
    intro n hn
    obtain ⟨ha,hb⟩ := mem_Ico.mp hn
    exact mem_Icc.mpr ⟨by omega,hb.le⟩)
  unfold mainTerm
  have hpos : 0 ≤ ∑ b ∈ denoms K, phiWeight b := sum_nonneg fun b _ => by unfold phiWeight; positivity
  constructor
  · positivity
  · rw [mul_assoc,pow_two]
    gcongr
    exact hpos.trans hphi

#print axioms model_sum
#print axioms card_bound
#print axioms main_bounds
end Arxiv.«2501.03234».ThetaPairedRowBand
