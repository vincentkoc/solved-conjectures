import HosoyaParityTailRecurrence
import HosoyaSplitParityClassification

/-! Exact criterion for two integer factors to satisfy split rational recurrences. -/
namespace Arxiv.«2211.10788».HosoyaRecurrenceProducts
open Polynomial HosoyaRadicalClasses
noncomputable section

private theorem constant_transfers {f g : ℕ→ℤ} {r d n : ℕ}
    (prod : ∀ i, f i*g i=(lucasFibonacciSum (r+d*i):ℤ))
    (h2 : f (n+2)=f n) (h4 : f (n+4)=f n) (h6 : f (n+6)=f n) :
    residual d (fun i => (f i:ℚ)) n=0 ∧ residual d (fun i => (g i:ℚ)) n=0 := by
  have pos : 0<lucasFibonacciSum (r+d*n) := by
    have := Nat.fib_pos.mpr (by omega : 0<r+d*n+2)
    unfold lucasFibonacciSum; omega
  have nz : (f n:ℚ)≠0 := by
    have fn : f n ≠ 0 := by intro z; have h := prod n; rw [z,zero_mul] at h; omega
    exact_mod_cast fn
  have value (i : ℕ) : (lucasFibonacciSum (r+d*i):ℚ)=(f i:ℚ)*(g i:ℚ) := by
    exact_mod_cast (prod i).symm
  constructor
  · simp only [residual,h2,h4,h6]
    ring
  · have h := upper_residual r d n
    simp only [residual,value,h2,h4,h6] at h
    apply (mul_eq_zero.mp (show (f n:ℚ)*residual d (fun i => (g i:ℚ)) n=0 by
      unfold residual; linear_combination h)).resolve_left nz

private theorem four_sites {f : ℕ→ℤ} {N n j : ℕ}
    (lo : 2*N≤n) (res : j=n%2)
    (c : ∀ m : ℕ, f (2*(N+m)+j)=f (2*N+j)) :
    f (n+2)=f n ∧ f (n+4)=f n ∧ f (n+6)=f n := by
  have hit (i : ℕ) : f (n+2*i)=f (2*N+j) := by
    convert c (n/2-N+i) using 2
    omega
  exact ⟨by simpa using (hit 1).trans (hit 0).symm,
    by simpa using (hit 2).trans (hit 0).symm,by simpa using (hit 3).trans (hit 0).symm⟩

theorem common_recurrence_of_parities {f g : ℕ→ℤ} {r d N : ℕ}
    (prod : ∀ i, f i*g i=(lucasFibonacciSum (r+d*i):ℤ))
    (profile : ∀ j : Fin 2, (∀ n : ℕ, f (2*(N+n)+j)=f (2*N+j)) ∨
                            (∀ n : ℕ, g (2*(N+n)+j)=g (2*N+j))) :
    (parityTailRecurrence d (2*N)).IsSolution (fun i => (f i:ℚ)) ∧
    (parityTailRecurrence d (2*N)).IsSolution (fun i => (g i:ℚ)) := by
  have both (n : ℕ) (lo : 2*N≤n) : residual d (fun i => (f i:ℚ)) n=0 ∧
      residual d (fun i => (g i:ℚ)) n=0 := by
    let j : Fin 2 := ⟨n%2,by omega⟩
    have hj : (j:ℕ)=n%2 := rfl
    rcases profile j with hf|hg
    · obtain ⟨h2,h4,h6⟩ := four_sites lo hj hf
      exact constant_transfers prod h2 h4 h6
    · obtain ⟨h2,h4,h6⟩ := four_sites lo hj hg
      exact (constant_transfers (fun i => (mul_comm _ _).trans (prod i)) h2 h4 h6).symm
  exact ⟨parityTail_solution _ _ _ (fun n h => (both n h).1),
    parityTail_solution _ _ _ (fun n h => (both n h).2)⟩

/-- On every positive-stride upper Hosoya progression, eventual constancy of one factor
on each parity is necessary and sufficient for both factors to satisfy rational linear
recurrences whose characteristic polynomials split over the golden quadratic field. -/
theorem split_factors_iff_parity_constants {r d : ℕ} (hd : 0<d) {f g : ℕ→ℤ}
    (prod : ∀ i, f i*g i=(lucasFibonacciSum (r+d*i):ℤ)) :
    (∃ E T : LinearRecurrence ℚ, E.IsSolution (fun i => (f i:ℚ)) ∧
      T.IsSolution (fun i => (g i:ℚ)) ∧ (E.charPoly.map (algebraMap ℚ Golden)).Splits ∧
      (T.charPoly.map (algebraMap ℚ Golden)).Splits) ↔
    ∃ N : ℕ, ∀ j : Fin 2, (∀ n : ℕ, f (2*(N+n)+j)=f (2*N+j)) ∨
                           (∀ n : ℕ, g (2*(N+n)+j)=g (2*N+j)) := by
  constructor
  · rintro ⟨E,T,hf,hg,sf,sg⟩
    exact arbitrary_order_split_factor_classification E T hf hg sf sg hd prod
  · rintro ⟨N,h⟩
    obtain ⟨hf,hg⟩ := common_recurrence_of_parities prod h
    exact ⟨_,_,hf,hg,parityTail_split _ _,parityTail_split _ _⟩

#print axioms common_recurrence_of_parities
#print axioms split_factors_iff_parity_constants
end
end Arxiv.«2211.10788».HosoyaRecurrenceProducts
