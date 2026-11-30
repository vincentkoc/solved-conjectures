import Green26MatchedRowEvaluation
import Green26TernaryTwoSiteMoment

/-! # The two highest collision energies of ternary basis cubes -/

open Finset Green26TernaryDifferenceWeights Green26RowKernelGeometry Green26TernarySupportMatching
  Green26MixedCubeEnergy Green26SecondEnergySupport Green26MatchedRowEvaluation
  Green26TernaryTwoSiteMoment
open scoped Classical

namespace Green26SharpEnergySpectrum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem one_extra_energy {L : Frame ι} (hL : OneExtra L) :
    energy L = 34 * 6^(Fintype.card ι-2) := by
  obtain ⟨σ,i,j,hσ,hij,he,hs⟩ := hL
  have hr (v : ι → F) (r : {s : ι // s ≠ i}) :
      digit (L (permute σ v) r) = digit (v r) := by
    rw [row_single L σ v r ?_,digit_mul (hσ r)]
    intro t hrt
    by_contra hn
    exact r.property (hs r t hrt hn).1
  have hi (v : ι → F) := row_double L σ v hij (fun b hib hjb => by
    by_contra hn
    exact hjb (hs i b hib hn).2.symm)
  unfold energy
  rw [← (permute σ).sum_comp (fun v => weight v * weight (L v))]
  convert! two_site i j hij (hσ i) he using 1
  apply sum_congr rfl
  intro v _
  rw [weight_permute,split_weight i v,split_weight i (L (permute σ v)),hi]
  have ht : weight (fun r : {s : ι // s ≠ i} => L (permute σ v) r) =
      weight (fun r : {s : ι // s ≠ i} => v r) := by
    unfold weight
    exact prod_congr rfl fun r _ => hr v r
  rw [ht]
  ring

theorem maximum_iff (L : Frame ι) : energy L = 6^Fintype.card ι ↔ Monomial L := by
  refine ⟨?_,monomial_energy⟩
  intro h
  by_contra hn
  have h' := second_bound L hn
  rw [h] at h'
  have hp : 0 < (6:ℕ)^Fintype.card ι := by positivity
  omega

theorem second_iff (L : Frame ι) :
    18 * energy L = 17 * 6^Fintype.card ι ↔ OneExtra L := by
  constructor
  · intro h
    apply rigid L _ h
    intro hmono
    rw [monomial_energy hmono] at h
    have hp : 0 < (6:ℕ)^Fintype.card ι := by positivity
    omega
  · intro h
    rw [one_extra_energy h]
    obtain ⟨_,i,j,_,hij,_⟩ := h
    have hcard := Fintype.one_lt_card_iff.mpr ⟨i,j,hij⟩
    calc
      _ = 17 * 6^((Fintype.card ι-2)+2) := by rw [pow_add]; ring
      _ = _ := by rw [Nat.sub_add_cancel (by omega : 2 ≤ Fintype.card ι)]

def shear {i j : ι} (hij : i ≠ j) : Frame ι :=
  LinearEquiv.transvection (f := (LinearMap.proj j : (ι → F) →ₗ[F] F))
    (v := Pi.single i 1) (Pi.single_eq_of_ne hij.symm _)

omit [Fintype ι] in
theorem shear_one_extra {i j : ι} (hij : i ≠ j) : OneExtra (shear hij) := by
  have formula (r c : ι) : entry (shear hij) r c =
      (if r = c then 1 else 0) + (if j = c ∧ r = i then 1 else 0) := by
    change ((Pi.single c 1 : ι → F) r + (Pi.single c 1 : ι → F) j * (Pi.single i 1 : ι → F) r) = _
    by_cases h : j = c <;> by_cases h' : r = i <;> simp [Pi.single_apply,h,h']
  refine ⟨Equiv.refl _,i,j,?_,hij,?_,?_⟩
  · intro r
    rw [Equiv.refl_apply,formula]
    have hn : ¬(j = r ∧ r = i) := fun h => hij (h.1.trans h.2).symm
    simp [hn]
  · rw [Equiv.refl_apply,formula]
    simp [hij]
  · intro a b hab he
    rw [Equiv.refl_apply,formula] at he
    by_contra hn
    have hn' : ¬(j = b ∧ a = i) := fun h => hn ⟨h.2,h.1.symm⟩
    simp [hab,hn'] at he

theorem second_attained (h : 2 ≤ Fintype.card ι) :
    ∃ L : Frame ι, ¬ Monomial L ∧ energy L = 34 * 6^(Fintype.card ι-2) := by
  obtain ⟨i,j,hij⟩ := Fintype.one_lt_card_iff.mp h
  have he := shear_one_extra hij
  refine ⟨shear hij,?_,one_extra_energy he⟩
  intro hm
  have hs := (second_iff _).mpr he
  rw [monomial_energy hm] at hs
  have hp : 0 < (6:ℕ)^Fintype.card ι := by positivity
  omega

end Green26SharpEnergySpectrum

#print axioms Green26SharpEnergySpectrum.one_extra_energy
#print axioms Green26SharpEnergySpectrum.maximum_iff
#print axioms Green26SharpEnergySpectrum.second_iff
#print axioms Green26SharpEnergySpectrum.shear_one_extra
#print axioms Green26SharpEnergySpectrum.second_attained
