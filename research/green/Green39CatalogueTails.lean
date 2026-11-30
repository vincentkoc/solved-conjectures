import Green39SampledExchange
import Green39BurntgogiSlice

/-! # Lower tails for catalogues of sample-dependent centre sets -/

open Finset Real Green39SampledCentreMaps Green39SampledHoleMeans Green39SampledExchange
open Green39SliceExtensions Green39IndependentSliceProbability
open scoped Classical Pointwise

namespace Green39CatalogueTails

variable {G : Type*} [Fintype G] [AddCommGroup G] {c : ℕ}

noncomputable def holes (F : Fin c → G ≃ G) (A : Finset G) : ℝ :=
  ((A+images F A)ᶜ.card:ℝ)

private theorem both_tails (F : Fin c → G ≃ G) {k : ℕ} (sample : k≤Fintype.card G)
    {u : ℝ} (hu : 0≤u) :
    chance (fun A => u ≤ meanHoles F k - holes F A) k ≤
      exp (-u^2/(2*(k:ℝ)*(2*c*k)^2)) ∧
    chance (fun A => u ≤ holes F A - meanHoles F k) k ≤
      exp (-u^2/(2*(k:ℝ)*(2*c*k)^2)) := by
  classical
  let P := (univ : Finset G)
  have mean_eq : Green39BurntgogiSlice.sliceMean P k (holes F) = meanHoles F k := by
    simp [Green39BurntgogiSlice.sliceMean,Green39BurntgogiSlice.mean,P,holes,meanHoles]
  have exch : Green39BurntgogiSlice.ExchangeLipschitz P k (holes F) (2*c*k) := by
    intro A hA B hB one
    have ac := (mem_powersetCard.mp hA).2
    have bc := (mem_powersetCard.mp hB).2
    simpa only [←ac,holes] using hole_exchange F (ac.trans bc.symm) one
  have hk : k ≤ P.card := by simpa [P] using sample
  have hL : (0:ℝ) ≤ 2*c*k := by positivity
  constructor
  · have tail := Green39BurntgogiSlice.sliceProbability_le_le hk exch hL hu
    rw [mean_eq] at tail
    simpa [Green39BurntgogiSlice.sliceProbability,P,chance,good] using tail
  · have tail := Green39BurntgogiSlice.sliceProbability_ge_le hk exch hL hu
    rw [mean_eq] at tail
    simpa [Green39BurntgogiSlice.sliceProbability,P,chance,good] using tail

theorem finite_tail (F : Fin c → G ≃ G) {k : ℕ} (sample : k≤Fintype.card G)
    {u : ℝ} (hu : 0≤u) :
    chance (fun A => u ≤ meanHoles F k - holes F A) k ≤
      exp (-u^2/(2*(k:ℝ)*(2*c*k)^2)) := (both_tails F sample hu).1

theorem finite_upper_tail (F : Fin c → G ≃ G) {k : ℕ} (sample : k≤Fintype.card G)
    {u : ℝ} (hu : 0≤u) :
    chance (fun A => u ≤ holes F A - meanHoles F k) k ≤
      exp (-u^2/(2*(k:ℝ)*(2*c*k)^2)) := (both_tails F sample hu).2

omit [AddCommGroup G] in
theorem chance_catalogue {ι : Type*} (I : Finset ι) (Q : ι → Finset G → Prop) (k : ℕ) :
    chance (fun A => ∃ i ∈ I, Q i A) k ≤ ∑ i ∈ I, chance (Q i) k := by
  classical
  have union_eq : good (fun A => ∃ i ∈ I, Q i A) k = I.biUnion (fun i => good (Q i) k) := by
    ext A
    simp only [good,mem_biUnion,mem_filter]
    constructor
    · rintro ⟨h, i, hi, q⟩; exact ⟨i,hi,h,q⟩
    · rintro ⟨i, hi, h, q⟩; exact ⟨h,i,hi,q⟩
  simp only [chance,←sum_div,union_eq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (card_biUnion_le : (I.biUnion (fun i => good (Q i) k)).card ≤ _)

theorem adaptive_catalogue {ι : Type*} (I : Finset ι) (maps : ι → Fin c → G ≃ G)
    {k : ℕ} (sample : k≤Fintype.card G) {floor u : ℝ} (hu : 0≤u)
    (means : ∀ i ∈ I, floor + u ≤ meanHoles (maps i) k) :
    chance (fun A => ∃ i ∈ I, holes (maps i) A ≤ floor) k ≤
      I.card * exp (-u^2/(2*(k:ℝ)*(2*c*k)^2)) := by
  classical
  refine (chance_catalogue I (fun i A => holes (maps i) A ≤ floor) k).trans ?_
  rw [←nsmul_eq_mul, ←sum_const]
  apply sum_le_sum
  intro i hi
  apply le_trans _ (finite_tail (maps i) sample hu)
  unfold chance
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast card_le_card (show good (fun A => holes (maps i) A ≤ floor) k ⊆
    good (fun A => u ≤ meanHoles (maps i) k-holes (maps i) A) k by
    intro A hA
    obtain ⟨hA,hit⟩ := mem_filter.mp hA
    apply mem_filter.mpr ⟨hA,?_⟩
    linarith only [hit,means i hi])

#print axioms finite_tail
#print axioms finite_upper_tail
#print axioms adaptive_catalogue

end Green39CatalogueTails
