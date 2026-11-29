import ThetaPrimitiveFirstMoment

/-! Harmonic weights in a collision of two residue classes. -/
namespace Arxiv.«2501.03234».ThetaHarmonicCollisions
open Finset Real
noncomputable section

def coeff (n : ℕ) : ℝ := (n:ℝ)⁻¹

theorem total {K : ℕ} (s : Finset ℕ) (hs : s⊆range K) : ∑ n∈s,coeff n≤(harmonic K:ℝ) := by
  have h : ∑ n∈range (K+1),coeff n=(harmonic K:ℝ) := by
    rw [sum_range_succ',harmonic];push_cast;simp [coeff]
  exact (sum_le_sum_of_subset_of_nonneg (f:=coeff) (hs.trans (range_mono (Nat.le_succ K)))
    (by intro i _ _;unfold coeff;positivity)).trans_eq h

theorem above {q K n : ℕ} (hq : 0 < q) (s : Finset ℕ) (hs : s⊆range K) :
    ∑ m∈s.filter (fun m => n < m ∧ n%q=m%q),coeff m≤(harmonic K:ℝ)/q := by
  let S := s.filter (fun m => n < m ∧ n%q=m%q)
  let f := fun m : ℕ => (m-n)/q
  have eqn (m : ℕ) (hm : m∈S) : f m*q+n=m := by
    obtain ⟨_,hlt,he⟩ := mem_filter.mp hm
    have hd : q∣m-n := (Nat.modEq_iff_dvd' hlt.le).mp he
    dsimp [f];rw [Nat.div_mul_cancel hd];omega
  have hi : Set.InjOn f S := fun i h j hj he => by rw [←eqn i h,←eqn j hj,he]
  have hiS : S.image f ⊆ range K := by
    intro j hj;obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr ((Nat.div_le_self ..).trans_lt ((Nat.sub_le ..).trans_lt (mem_range.mp (hs (mem_filter.mp hi).1))))
  have cost (m : ℕ) (hm : m∈S) : coeff m≤coeff (f m)/q := by
    have h₁ := (mem_filter.mp hm).2.1
    have h₂ := eqn m hm
    have h₃ : 0 < f m := by by_contra! h;rw [show f m=0 by omega,zero_mul,zero_add] at h₂;omega
    have h₄ : f m*q ≤ m := by omega
    have E : (f m:ℝ)*q ≤ m := by exact_mod_cast h₄
    dsimp [coeff]
    rw [div_eq_mul_inv,←mul_inv_rev]
    exact inv_anti₀ (by positivity) (by simpa [mul_comm] using E)
  have hh := total (S.image f) hiS
  rw [sum_image hi] at hh
  apply (sum_le_sum cost).trans
  rw [←sum_div]
  exact div_le_div_of_nonneg_right hh (by positivity)

theorem finite {q N K : ℕ} (hq : 0 < q) (hN : 0 < N) (s : Finset ℕ) (hs : s⊆Ico N K) :
    ∑ n∈s,∑ m∈s,(if n%q=m%q then coeff n*coeff m else 0)≤
      (harmonic K:ℝ)/N+2*(harmonic K:ℝ)^2/q := by
  classical
  have hsk : s⊆range K := fun i hi => mem_range.mpr (mem_Ico.mp (hs hi)).2
  let t := fun n m => if n < m ∧ n%q=m%q then coeff n*coeff m else 0
  have cell (n m : ℕ) : (if n%q=m%q then coeff n*coeff m else 0)=
      (if n=m then (coeff n)^2 else 0)+t n m+t m n := by
    rcases lt_trichotomy n m with h|h|h
    · by_cases e : n%q=m%q <;> simp [t,h,h.ne,not_lt_of_ge h.le,e,eq_comm]
    · subst m;simp [t,pow_two]
    · by_cases e : n%q=m%q <;> simp [t,h,h.ne',not_lt_of_ge h.le,e,eq_comm,mul_comm]
  have upper (n : ℕ) : ∑ m∈s,t n m≤coeff n*((harmonic K:ℝ)/q) := by
    have eqn : (∑ m∈s,t n m)=coeff n*∑ m∈s.filter (fun m => n < m ∧ n%q=m%q),coeff m := by
      simp [t,mul_sum,sum_filter,mul_ite]
    rw [eqn];exact mul_le_mul_of_nonneg_left (above hq s hsk) (by unfold coeff;positivity)
  have hH : 0≤(harmonic K:ℝ) := by
    simpa using total (K:=K) ∅ (empty_subset _)
  have upr : ∑ n∈s,∑ m∈s,t n m≤(harmonic K:ℝ)^2/q := by
    apply (sum_le_sum (fun n _ => upper n)).trans
    rw [←sum_mul]
    exact (mul_le_mul_of_nonneg_right (total s hsk) (by positivity)).trans_eq (by ring)
  have diag : ∑ n∈s,(coeff n)^2≤(harmonic K:ℝ)/N := by
    calc _ ≤ ∑ n∈s,coeff n/N := by
          apply sum_le_sum;intro n hn;rw [pow_two,div_eq_mul_inv]
          apply mul_le_mul_of_nonneg_left _ (by unfold coeff;positivity)
          exact inv_anti₀ (Nat.cast_pos.mpr hN) (Nat.cast_le.mpr (mem_Ico.mp (hs hn)).1)
         _ ≤ _ := by rw [←sum_div];exact div_le_div_of_nonneg_right (total s hsk) (by positivity)
  simp_rw [cell,sum_add_distrib]
  have rev : (∑ n∈s,∑ m∈s,t m n)=∑ n∈s,∑ m∈s,t n m := sum_comm
  rw [rev]
  have eqn (n : ℕ) (hn : n∈s) : (∑ m∈s,if n=m then (coeff n)^2 else 0)=(coeff n)^2 := by simp [hn]
  rw [sum_congr rfl eqn]
  rw [show 2*(harmonic K:ℝ)^2/q=2*((harmonic K:ℝ)^2/q) by ring]
  linarith only [diag,upr]

#print axioms above
#print axioms finite
end
end Arxiv.«2501.03234».ThetaHarmonicCollisions
