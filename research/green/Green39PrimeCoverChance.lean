import Green39PrimeVacancyVariance
import Green39SharpAffineHoles

/-!
# The probability of complete coverage from the two vacancy moments

Cauchy–Schwarz on the nonzero support gives a finite bound for each prescribed template.
-/

open Finset Green39PrimeVacancyVariance Green39FixedTemplateMeans Green39BurntgogiSlice
open Green39IndependentSliceProbability Green39SliceExtensions Green39SharpAffineHoles
open scoped Pointwise Classical

namespace Green39PrimeCoverChance

noncomputable local instance {p : ℕ} : DecidableEq (ZMod p) := Classical.decEq _

private theorem supported {I : Type*} (s : Finset I) (P : I → Prop) (f : I → ℝ)
    (outside : ∀ i ∈ s, ¬P i → f i=0) :
    (∑ i ∈ s, f i)^2 ≤ ((s.filter P).card:ℝ)*∑ i ∈ s, (f i)^2 := by
  classical
  have eq : ∑ i ∈ s.filter P, f i = ∑ i ∈ s, f i := by
    apply sum_subset (filter_subset ..)
    intro i hi miss; exact outside i hi (by simpa [hi] using miss)
  have eq' : ∑ i ∈ s.filter P, (f i)^2 = ∑ i ∈ s, (f i)^2 := by
    apply sum_subset (filter_subset ..)
    intro i hi miss; rw [outside i hi (by simpa [hi] using miss)];norm_num
  have h := sq_sum_le_card_mul_sum_sq (s := s.filter P) (f := f)
  rw [eq,eq'] at h
  exact h

theorem second_moment {G : Type*} [Fintype G] [AddCommGroup G] (T : Finset G)
    (k : ℕ) :
    (sliceMean univ k (holes T))^2 ≤ chance (fun A => A+T≠univ) k *
      sliceMean univ k (fun A => (holes T A)^2) := by
  let X := (univ : Finset G).powersetCard k
  have zero (A : Finset G) (_ : A∈X) (h : ¬(A+T≠univ)) : holes T A=0 := by
    unfold holes; simp [not_ne_iff.mp h]
  have h := supported X (fun A => A+T≠univ) (holes T) zero
  have count : X.card=(Fintype.card G).choose k := by simp [X]
  unfold sliceMean mean chance good
  simp only [← count, div_pow, div_mul_div_comm]
  simp only [X, pow_two] at h ⊢
  exact div_le_div_of_nonneg_right h (mul_self_nonneg _)

theorem success {p : ℕ} [NeZero p] (hp : p.Prime) (T : Finset (ZMod p)) (fit : 2*T.card≤p)
    (k : ℕ) (room : k≤p-T.card) :
    chance (fun A => A+T=univ) k*(meanCount p T.card k+scale p T.card k) ≤ scale p T.card k := by
  let m := T.card
  have kn : k≤p := by omega
  have kp : k≤Fintype.card (ZMod p) := by simpa using kn
  have μ : 0 < meanCount p m k := by
    unfold meanCount
    have pp : 0<(p:ℝ) := by exact_mod_cast hp.pos
    have h : 0<((p-m).choose k:ℝ) := by exact_mod_cast Nat.choose_pos room
    have j : 0<(p.choose k:ℝ) := by exact_mod_cast Nat.choose_pos kn
    positivity
  let P := chance (fun A => A+T=univ) k
  let Q := chance (fun A => A+T≠univ) k
  have qp : 0≤Q := by dsimp [Q,chance];positivity
  have prob : P+Q=1 := complement_chance kp _
  have bound := (second_moment T k).trans
    (mul_le_mul_of_nonneg_left (second_bound hp T fit k room) qp)
  rw [exact_mean] at bound
  change (meanCount p m k)^2 ≤ Q*(meanCount p m k*(meanCount p m k+scale p m k)) at bound
  have a : meanCount p m k ≤ Q*(meanCount p m k+scale p m k) := by
    apply (mul_le_mul_iff_right₀ μ).mp
    nlinarith only [bound]
  change P*(meanCount p m k+scale p m k) ≤ scale p m k
  rw [show P = 1-Q by linarith only [prob]]
  nlinarith only [a]

#print axioms second_moment
#print axioms success

end Green39PrimeCoverChance
