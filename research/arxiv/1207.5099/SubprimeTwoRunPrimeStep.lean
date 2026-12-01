import SubprimeTwoRunCoprime

/-! Prime-sum steps on nonconstant positive periods, as in Guy–Khovanova–Salazar, Proposition 2. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».TwoRun

def PositiveState (s : ℕ × ℕ) : Prop := 0 < s.1 ∧ 0 < s.2

theorem subprime_two_le (n : ℕ) (hn : 2 ≤ n) : 2 ≤ subprimePart n := by
  by_cases hp : n.Prime
  · simpa [subprimePart,hn.not_gt,hp] using hn
  · rw [subprimePart,if_neg hn.not_gt,if_neg hp]
    exact (Nat.minFac_prime (by omega : n ≠ 1)).two_le.trans (Nat.minFac_le_div (by omega) hp)

theorem iterate_positive (s : ℕ × ℕ) (h : PositiveState s) (n : ℕ) : PositiveState ((step^[n]) s) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨hx,hy⟩ := ih
    exact ⟨hy, Nat.zero_lt_of_lt (subprime_two_le _ (by omega))⟩

theorem composite_bound (n : ℕ) (hn : 2 ≤ n) (hp : ¬n.Prime) : 2 * subprimePart n ≤ n := by
  have hd : 2 ≤ divisor n := by simpa [divisor,hp] using (Nat.minFac_prime (by omega : n≠1)).two_le
  exact (Nat.mul_le_mul_right (subprimePart n) hd).trans_eq (divisor_mul hn)

def peak (s : ℕ × ℕ) : ℕ := max s.1 s.2

theorem prime_in_period (s : ℕ × ℕ) (hs : PositiveState s) (hne : s.1 ≠ s.2)
    {L : ℕ} (hL : 0 < L) (hr : Function.IsPeriodicPt step L s) :
    ∃ j < L, Nat.Prime (((step^[j]) s).1+((step^[j]) s).2) := by
  by_contra! hno
  let A := fun j => (step^[j]) s
  have hprime (j : ℕ) : ¬((A j).1+(A j).2).Prime := by
    have := hno (j%L) (Nat.mod_lt _ hL)
    rwa [hr.iterate_mod_apply] at this
  have hstep (j : ℕ) : A (j+1) = step (A j) := Function.iterate_succ_apply' _ _ _
  have hb (j : ℕ) : 2*(A (j+1)).2 ≤ (A j).1+(A j).2 := by
    rw [hstep]
    obtain ⟨hx,hy⟩ := iterate_positive s hs j
    exact composite_bound _ (show 2≤((step^[j]) s).1+((step^[j]) s).2 by omega) (hprime j)
  have hfst (j : ℕ) : (A (j+1)).1=(A j).2 := by rw [hstep]; rfl
  have hmono : Antitone (fun j => peak (A j)) := by
    apply antitone_nat_of_succ_le
    intro j
    have h := hb j
    unfold peak
    rw [hfst]
    omega
  have h₀ := hb 0
  have h₁ := hb 1
  have hf₀ := hfst 0
  have hf₁ := hfst 1
  have he₀ : A 0=s := rfl
  rw [he₀] at h₀ hf₀
  norm_num at h₀ h₁ hf₀ hf₁
  have hz : (A 1).2 < max s.1 s.2 := by
    rcases lt_or_gt_of_ne hne with h | h
    · rw [max_eq_right h.le]; omega
    · rw [max_eq_left h.le]; omega
  have hdrop : peak (A 2) < peak s := by
    unfold peak
    apply max_lt <;> have := le_max_right s.1 s.2 <;> omega
  have hlast := hmono (show 2 ≤ 2*L by omega)
  have hret : A (2*L) = s := (hr.const_mul 2).eq
  change peak (A (2*L)) ≤ peak (A 2) at hlast
  rw [hret] at hlast
  omega

theorem periodic_coprime (s : ℕ × ℕ) (hs : PositiveState s) (hne : s.1 ≠ s.2)
    {L : ℕ} (hL : 0 < L) (hr : Function.IsPeriodicPt step L s) : s.1.Coprime s.2 := by
  obtain ⟨j,hj,hp⟩ := prime_in_period s hs hne hL hr
  obtain ⟨ha,hb⟩ := iterate_positive s hs j
  exact coprime_prime_at s hr hj.le ha hb hp

end Arxiv.«1207.5099».TwoRun

#print axioms Arxiv.«1207.5099».TwoRun.periodic_coprime
