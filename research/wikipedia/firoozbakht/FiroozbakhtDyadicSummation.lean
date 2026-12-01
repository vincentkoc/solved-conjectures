import Mathlib

/-! Sum a dyadic exceptional-count estimate over an initial interval. -/

open Finset Filter Real
namespace Firoozbakht.GlobalInversions

theorem prefix_of_dyadic (P : ℕ → Prop) {D : ℝ} (dp : 0≤D)
    (dyad : ∀ᶠ N : ℕ in atTop, ∀ E : Finset ℕ, E ⊆ Ico N (2*N) →
      (∀ x ∈ E, P x) → log N*E.card ≤ D*N) :
    ∃ C : ℝ, 0<C ∧ ∀ M : ℕ, ∀ E : Finset ℕ, E ⊆ range M →
      (∀ x ∈ E, P x) → log M*E.card ≤ C*M := by
  classical
  obtain ⟨A,ha⟩ := eventually_atTop.mp dyad
  let T := 2*A+16
  let C := 1+max (8*D) (log T)
  have dc : 8*D ≤ C := by dsimp [C]; linarith only [le_max_left (8*D) (log (T:ℝ))]
  have lc : log (T:ℝ) ≤ C := by dsimp [C]; linarith only [le_max_right (8*D) (log (T:ℝ))]
  have cp : 0<C := by dsimp [C]; linarith only [dp,le_max_left (8*D) (log (T:ℝ))]
  refine ⟨C,cp,?_⟩
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro E inside good
    by_cases small : M≤T
    · by_cases mz : M=0
      · simp [mz]
      have mpos : (0:ℝ)<M := by exact_mod_cast Nat.pos_of_ne_zero mz
      have cap := (log_le_log mpos (Nat.cast_le.mpr small)).trans lc
      have size : E.card ≤ M := by simpa using card_le_card inside
      exact mul_le_mul cap (by exact_mod_cast size) (by positivity) cp.le
    let n := (M+1)/2
    have nb : A ≤ n := by dsimp [n,T] at *; omega
    have siz : 4≤n := by dsimp [n,T] at *; omega
    have lt : n < M := by dsimp [n,T] at *; omega
    have pair : M≤2*n := by dsimp [n]; omega
    have trip : 7*n ≤ 4*M := by dsimp [n,T] at *; omega
    let L := E.filter (·<n)
    let R := E.filter (n≤·)
    have count : L.card+R.card=E.card := by
      simpa [L,R,not_lt] using E.card_filter_add_card_filter_not (fun x => x<n)
    have left := ih n lt L (fun i hi => mem_range.mpr (mem_filter.mp hi).2)
      (fun i hi => good i (mem_filter.mp hi).1)
    have right := ha n nb R (fun i hi => mem_Ico.mpr ⟨(mem_filter.mp hi).2,
      (mem_range.mp (inside (mem_filter.mp hi).1)).trans_le pair⟩)
      (fun i hi => good i (mem_filter.mp hi).1)
    have z : log (n:ℝ)*E.card ≤ (C+D)*n := by
      rw [←count,Nat.cast_add,mul_add,add_mul]
      exact add_le_add left right
    have log4 : 2*log 2 ≤ log (n:ℝ) := by
      have id : 2*log 2=log (4:ℝ) := by
        rw [show (4:ℝ)=2*2 by norm_num,log_mul (by norm_num) (by norm_num)]; ring
      rw [id]; exact log_le_log (by norm_num) (by exact_mod_cast siz)
    have mpos : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
    have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have logs := log_le_log mpos (show (M:ℝ) ≤ 2*n by exact_mod_cast pair)
    rw [log_mul (by norm_num) np.ne'] at logs
    have rlog : 2*log (M:ℝ) ≤ 3*log (n:ℝ) := by linarith
    have num : 7*(n:ℝ) ≤ 4*M := by exact_mod_cast trip
    nlinarith only [mul_le_mul_of_nonneg_right rlog (Nat.cast_nonneg (α:=ℝ) E.card),z,
      mul_le_mul_of_nonneg_right dc np.le,mul_le_mul_of_nonneg_left num cp.le,
      mul_nonneg cp.le np.le]

#print axioms Firoozbakht.GlobalInversions.prefix_of_dyadic
end Firoozbakht.GlobalInversions
