import SubprimeSimultaneousFixedPoints

/-! # Transfer to the Schinzel–Szekeres function in Saias's dense-divisor estimate -/

namespace Arxiv.«1207.5099».RayFixedPoints
open Finset Real

/-- At one this is one. At integers at least two it is the largest product of a divisor
greater than one with its least prime divisor. -/
def divisorPeak (g : ℕ) : ℕ :=
  if g=1 then 1 else (g.divisors.filter (1<·)).sup (fun d ↦ d*d.minFac)

theorem split_iff_divisor {T g : ℕ} (hg : 0<g) : AdmitsSplit T g ↔
    ∃ d : ℕ, d∣g ∧ 1<d ∧ T*g≤d*d.minFac := by
  constructor
  · rintro ⟨b,d,_,hd,rfl,gap⟩
    refine ⟨d,dvd_mul_left ..,hd,?_⟩
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul_left d gap
  · rintro ⟨d,⟨b,eq⟩,hd,bound⟩
    have bp : 0<b := by
      apply Nat.pos_of_ne_zero
      intro z
      simp [eq,z] at hg
    refine ⟨b,d,bp,hd,by simpa only [Nat.mul_comm] using eq,?_⟩
    exact Nat.le_of_mul_le_mul_left (show d*(T*b) ≤ d*d.minFac by
      simpa only [eq,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using bound) (by omega)

theorem peak_lt_of_no_split {T g : ℕ} (hg : 1<g) (tp : 0<T)
    (no : ¬AdmitsSplit T g) : divisorPeak g<T*g := by
  have pos : 0<T*g := Nat.mul_pos tp (by omega)
  rw [divisorPeak,if_neg (by omega : g≠1)]
  apply (Finset.sup_lt_iff pos).mpr
  intro d hd
  obtain ⟨dv,large⟩ := mem_filter.mp hd
  exact lt_of_not_ge (fun b ↦ no ((split_iff_divisor (by omega)).mpr
    ⟨d,(Nat.mem_divisors.mp dv).1,large,b⟩))

def denseMultipliers (T X : ℕ) := (Icc 1 X).filter (fun g ↦ divisorPeak g ≤ g*T)

theorem exceptions_subset_dense {M X : ℕ} (mp : 0<M) :
    exceptions M X ⊆ denseMultipliers (2*M) X := by
  classical
  intro g hg
  obtain ⟨inside,bad⟩ := mem_filter.mp hg
  refine mem_filter.mpr ⟨inside,?_⟩
  have gp := (mem_Icc.mp inside).1
  by_cases one : g=1
  · simp [one,divisorPeak]; omega
  have no : ¬AdmitsSplit (2*M) g := fun hyp ↦ bad (fun _ _ hx hy size ↦ all_rays_of_split hyp hx hy size)
  simpa only [Nat.mul_comm g (2*M)] using
    (peak_lt_of_no_split (by omega : 1<g) (by omega : 0<2*M) no).le

/-- Saias's uniform dense-divisor upper bound supplies the same constant for the
exceptional scalars of the canonical recurrence. -/
theorem saias_transfer {C : ℝ} (upper : ∀ X T : ℕ, 2≤T → T≤X →
    ((denseMultipliers T X).card:ℝ)*log X ≤ C*X*log T)
    {M X : ℕ} (mp : 0<M) (size : 2*M≤X) :
    ((exceptions M X).card:ℝ)*log X ≤ C*X*log (2*M:ℕ) := by
  have le : ((exceptions M X).card:ℝ) ≤ (denseMultipliers (2*M) X).card := by
    exact_mod_cast card_le_card (exceptions_subset_dense mp)
  exact (mul_le_mul_of_nonneg_right le (log_natCast_nonneg _)).trans (upper _ _ (by omega) size)

end Arxiv.«1207.5099».RayFixedPoints

#print axioms Arxiv.«1207.5099».RayFixedPoints.split_iff_divisor
#print axioms Arxiv.«1207.5099».RayFixedPoints.peak_lt_of_no_split
#print axioms Arxiv.«1207.5099».RayFixedPoints.exceptions_subset_dense
#print axioms Arxiv.«1207.5099».RayFixedPoints.saias_transfer
