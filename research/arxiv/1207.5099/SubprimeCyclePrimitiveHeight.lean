import SubprimeCycleActualWord
import SubprimeCycleIntegralRows

/-! A positive primitive fixed vector of the original return matrix has bounded coordinates. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».CycleHeight

open TwoRun

private theorem second_le {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℕ)
    (hd : ∀ i, 0 < d i) {t : List ι} (ht : t ≠ []) {s : ℕ × ℕ}
    (hs : PositiveState s) (hc : s.1.Coprime s.2)
    (ret : (matrixOf d t).act (liftPair s) = liftPair s) : s.2 ≤ ∏ i, d i := by
  let D := ∏ i, d i
  let A := clearedMass d (paths t).a
  let B := clearedMass d (paths t).b
  have hA : (A:ℚ) = (D:ℚ)*mass d (paths t).a := cast_clearedMass d hd _
  have hB : (B:ℚ) = (D:ℚ)*mass d (paths t).b := cast_clearedMass d hd _
  have hD : 0 < D := Finset.prod_pos (fun i _ => hd i)
  have hpos : 0 < B := by
    have mem : ∃ u, u ∈ (paths t).b := by
      cases t with
      | nil => contradiction
      | cons i l => exact ⟨l.toFinset, by simp [paths]⟩
    obtain ⟨u,hu⟩ := mem
    have hp := mass_pos_of_mem d hd _ hu
    exact_mod_cast (show (0:ℚ) < B by rw [hB]; positivity)
  have row := congrArg Prod.fst ret
  change mass d (paths t).a * s.1 + mass d (paths t).b * s.2 = (s.1:ℚ) at row
  have eqn : A*s.1+B*s.2 = D*s.1 := by
    exact_mod_cast (show (A:ℚ)*s.1+(B:ℚ)*s.2=(D:ℚ)*s.1 by
      rw [hA,hB]
      linear_combination (D:ℚ)*row)
  have hlt : A < D := by
    have hby := Nat.mul_pos hpos hs.2
    exact Nat.lt_of_mul_lt_mul_right (show A*s.1 < D*s.1 by omega)
  have eqdiff : (D-A)*s.1=B*s.2 := by rw [Nat.sub_mul]; omega
  have dvd : s.2 ∣ D-A := hc.symm.dvd_of_dvd_mul_right (eqdiff ▸ dvd_mul_left _ _)
  exact (Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) dvd).trans (Nat.sub_le ..)

def periodHeight (L : ℕ) : ℕ := (2^(L+1)+2)^(2^L)

theorem primitive_second {s : ℕ × ℕ} (hs : PositiveState s) (hc : s.1.Coprime s.2)
    {L : ℕ} (hL : 2 ≤ L) (ret : (step^[L]) s=s) : s.2 ≤ periodHeight L := by
  have eq := actual_transfer hs (le_refl L)
  rw [ret] at eq
  have ne : history L L le_rfl ≠ [] := by
    intro h
    have hh := congrArg List.length h
    simp at hh
    omega
  exact (second_le _ (fun i : Fin L => actualDivisor_pos s i) ne hs hc eq).trans
    (actual_period_divisors hs hL ret)

theorem period_height {s : ℕ × ℕ} (hs : PositiveState s) (hne : s.1 ≠ s.2)
    {L : ℕ} (hL : 2 ≤ L) (ret : (step^[L]) s=s) :
    s.1 ≤ periodHeight L ∧ s.2 ≤ periodHeight L := by
  have hc := periodic_coprime s hs hne (by omega : 0 < L) ret
  refine ⟨?_, primitive_second hs hc hL ret⟩
  let u := (step^[L-1]) s
  have hpre : step u = s := by
    change step ((step^[L-1]) s) = s
    rw [← Function.iterate_succ_apply' step (L-1) s, show (L-1).succ = L by omega]
    exact ret
  have hcop : u.1.Coprime u.2 := by
    change pairGcd u = 1
    exact (gcd_period s ret (Nat.sub_le L 1)).trans hc.gcd_eq_one
  have hret : (step^[L]) u = u := by
    change (step^[L]) ((step^[L-1]) s) = _
    rw [Function.Commute.iterate_iterate_self step L (L-1) s,ret]
  have upper := primitive_second (iterate_positive _ hs _) hcop hL hret
  exact (congrArg Prod.fst hpre).symm ▸ upper

#print axioms Arxiv.«1207.5099».CycleHeight.primitive_second
#print axioms Arxiv.«1207.5099».CycleHeight.period_height

end Arxiv.«1207.5099».CycleHeight
