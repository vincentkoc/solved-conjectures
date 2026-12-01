import HosoyaRowCompleteCycles
import HosoyaPrimeRowProgression
import HosoyaRowEulerBanks
import Mathlib.Data.Nat.GCD.BigOperators

/-! Reduced progressions of nontrivial determinant Hosoya rows have
arbitrarily few columns lacking many distinct large prime factors. -/
namespace Arxiv.«2211.10788».DeterminantRows
open Finset
open scoped Classical
noncomputable section

theorem weighted_row_bound (S : Finset ℕ) (prime : ∀ q∈S,q.Prime) {B r : ℕ}
    (big : ∀ q∈S,5≤q ∧ B<witness q) (row : modulus S∣r+2) (rp : 2≤r) (k : ℕ) :
    ((sparseColumns B k r).card:ℝ)≤((r:ℝ)+2)*(2:ℝ)^k*∏ q∈S,(1-1/(q:ℝ)) := by
  have fact : (∏ i : S,(((i:ℕ):ℝ)-1))=(modulus S:ℝ)*∏ q∈S,(1-1/(q:ℝ)) := by
    unfold modulus
    push_cast
    rw [←Finset.prod_coe_sort S (fun q : ℕ => 1-1/(q:ℝ)),←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have nz : ((i:ℕ):ℝ)≠0 := by exact_mod_cast (prime i i.2).ne_zero
    field_simp
  have div : (((r+2)/modulus S:ℕ):ℝ)*(modulus S:ℝ)=(r:ℝ)+2 := by exact_mod_cast Nat.div_mul_cancel row
  have le := complete_cycle_bound S prime big row rp k
  rw [fact] at le
  calc _ ≤ _ := le
       _ = _ := by rw [←div];ring

theorem sparse_progression (B k : ℕ) {ε : ℝ} (ep : 0<ε) :
    ∃ D a : ℕ, 0<D ∧ a.Coprime D ∧ ∀ r≥8, r ≡ a [MOD D] →
      r%3=2 ∧ 7∣lucasFibonacciSum (r-3) ∧ 7<lucasFibonacciSum (r-3) ∧
      ((sparseColumns B k r).card:ℝ)<ε*r := by
  obtain ⟨C,hC⟩ := large_witnesses B
  obtain ⟨S,pr,small⟩ := small_euler_bank (max 24 C) (show 0<ε/(2*(2:ℝ)^k) by positivity)
  have prime (q) (h : q∈S) := (pr q h).1
  have big (q) (h : q∈S) : 5≤q ∧ B<witness q := by
    have lt := (pr q h).2
    exact ⟨by omega,hC q (by omega) (prime q h)⟩
  have mc : Nat.Coprime 24 (modulus S) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro i _
    have lt := (pr i i.2).2
    exact ((prime i i.2).coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide : 0<24) (by omega))).symm
  have qp : 0 < modulus S := Finset.prod_pos (fun (i : S) _ => (prime i i.2).pos)
  obtain ⟨a,cop,cl⟩ := reduced_row_class qp mc
  refine ⟨24*modulus S,a,by positivity,cop,?_⟩
  intro r rp h
  obtain ⟨res,row⟩ := cl r h
  have three := res.of_dvd (by decide : 3∣24)
  change r%3=23%3 at three
  have seven := third_multiple_seven res rp
  rw [third_column] at seven
  refine ⟨three,seven.1,seven.2,?_⟩
  have upper := weighted_row_bound S prime big row (by omega) k
  have tight := (lt_div_iff₀ (by positivity : 0<(2*(2:ℝ)^k))).mp small
  have rr : (2:ℝ)≤r := by exact_mod_cast (by omega : 2≤r)
  have e : ((r:ℝ)+2)*((2:ℝ)^k*∏ q∈S,(1-1/(q:ℝ)))<((r:ℝ)+2)*(ε/2) :=
    mul_lt_mul_of_pos_left (by linarith only [tight]) (by positivity)
  calc _ ≤ _ := upper
       _ < _ := (mul_assoc _ _ _).le.trans_lt e
       _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr rr) ep.le]

theorem prime_rows (B k M : ℕ) {ε : ℝ} (ep : 0<ε) :
    ∃ r>M,r.Prime ∧ r%3=2 ∧ 7∣lucasFibonacciSum (r-3) ∧ 7<lucasFibonacciSum (r-3) ∧
      ((sparseColumns B k r).card:ℝ)<ε*r := by
  obtain ⟨D,a,pos,cop,rows⟩ := sparse_progression B k ep
  obtain ⟨r,gt,prime,res⟩ := Nat.forall_exists_prime_gt_and_modEq (max M 8) pos.ne' cop
  exact ⟨r,by omega,prime,rows r (by omega) res⟩

#print axioms weighted_row_bound
#print axioms sparse_progression
#print axioms prime_rows
end
end Arxiv.«2211.10788».DeterminantRows
