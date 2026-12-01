import CunninghamJonesSmoothBoxCertificate
import CunninghamJonesSmoothMixedSemiprimes
import CunninghamJonesSmoothMixedPrimeDegrees

/-! Jones's fourth polynomial parameter for every degree with a 5-smooth
successor. Mathlib's smoothNumbers uses a strict prime cutoff. -/

namespace CunninghamChain.CyclicJones.SmoothFold
open Finset Polynomial
open scoped Polynomial

private theorem remaining_good {j : ℕ} (h : j∈remaining) : Good j := by
  simp only [remaining,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact prime_179
  · exact semiprime_299
  · exact prime_359
  · exact prime_599
  · exact prime_719
  · exact semiprime_1199
  · exact prime_1439
  · exact prime_2399
  · exact prime_2879
  · exact prime_4799
  · exact semiprime_5759
  · exact semiprime_9599
  · exact prime_11519

theorem smooth_multiple (a b c : ℕ) : Good (30*smoothPart a b c-1) := by
  apply finite_smooth_test.mpr _ a b c
  intro A ha B hb C hc
  let N := 30*smoothPart A B C
  have np : 0<N := Nat.mul_pos (by decide) (smooth_positive ..)
  have deg : N-1+1=30*smoothPart A B C := Nat.sub_add_cancel np
  have table := box_arithmetic ⟨A,by omega⟩ ⟨B,by omega⟩ ⟨C,by omega⟩
  change ((A=0 ∧ B=0) ∨ (A=0 ∧ C=0) ∨ (B=0 ∧ C=0)) ∨
    N-1∈remaining ∨ periods.any (fun d => decide (d∣period N ∧ 2*markCount d≤width N))=true at table
  rcases table with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)|short|hit
  · simpa [smoothPart] using (complete_rays C).2
  · simpa [smoothPart] using (complete_rays B).1
  · simpa [smoothPart] using binary_ray A
  · exact remaining_good short
  · obtain ⟨d,hd,h⟩ := List.any_eq_true.mp hit
    have good : certified d := by simpa [periods,certified] using hd
    have both := of_decide_eq_true h
    apply excluded_subperiod deg good
    · rw [deg];exact both.1
    · rw [deg];exact both.2

theorem smooth_powers_iff {j a b c : ℕ} (hj : 0<j) (succ : j+1=smoothPart a b c) :
    Good j ↔ j≠9 := by
  constructor
  · rintro hi rfl
    have hr := (jones_rational_root_iff 9 9 (by decide) (by decide) (by decide) (by decide) (-2)).mpr ⟨rfl,rfl⟩
    have hd := natDegree_eq_of_degree_eq_some (degree_eq_one_of_irreducible_of_root hi hr)
    rw [natDegree_map_eq_of_injective Int.cast_injective,(jonesSumPolynomial_shape _ _).1] at hd
    exact (by decide : (9:ℕ)≠1) hd
  · intro ne
    by_contra red
    obtain eq|⟨ap,_,bp,_,cp,_⟩ := all_smooth_degrees hj succ red
    · exact ne eq
    obtain ⟨A,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a≠0)
    obtain ⟨B,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b≠0)
    obtain ⟨C,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c≠0)
    have deg : j+1=30*smoothPart A B C := by rw [succ];simp only [smoothPart,pow_succ];ring
    have good := smooth_multiple A B C
    rw [←deg] at good
    exact red good

/-- Every prime divisor of j+1 is at most five. The sole reducible degree
in this family is nine, at which the polynomial has the root −2. -/
theorem fourth_smooth_iff {j : ℕ} (hj : 0<j) (h : j+1∈Nat.smoothNumbers 6) :
    Irreducible ((jonesSumPolynomial (jonesConstant 9) j).map (Int.castRingHom ℚ)) ↔ j≠9 := by
  let n := j+1
  have sub : n.primeFactors ⊆ ({2,3,5}:Finset ℕ) := by
    have all := Nat.primeFactors_subset_of_mem_smoothNumbers h
    have eq : Nat.primesBelow 6=({2,3,5}:Finset ℕ) := by decide
    exact eq ▸ all
  have prod := Nat.prod_primeFactors_pow_factorization (n:=n) (Nat.succ_ne_zero j)
  have extend : ∏ p ∈ n.primeFactors,p^n.factorization p =
      ∏ p ∈ ({2,3,5}:Finset ℕ),p^n.factorization p := by
    apply Finset.prod_subset sub
    intro p _ absent
    have z : n.factorization p=0 := Finsupp.notMem_support_iff.mp absent
    simp [z]
  have deg : n=smoothPart (n.factorization 2) (n.factorization 3) (n.factorization 5) := by
    simpa [smoothPart,mul_assoc] using prod.trans extend
  exact smooth_powers_iff hj deg

#print axioms smooth_multiple
#print axioms smooth_powers_iff
#print axioms fourth_smooth_iff
end CunninghamChain.CyclicJones.SmoothFold
