import Erdos36CoarseColourMass
import Erdos36SmoothedLagComparison

/-! Only the last K coarse cells can see the right boundary of the fine
partition. Every fixed lag charges each such cell at most once. -/

open Finset Erdos36 Erdos36MovingWindowWeights Erdos36CoarseColourMass Erdos36SmoothedLagComparison

namespace Erdos36BoundaryDeficit

def loss (N : ℤ) (K : ℕ) (i : ℤ) : ℝ := bit (Ico (N-K) N) i

theorem total_loss (J : Finset ℤ) (N d : ℤ) (K : ℕ) :
    ∑ i∈J,loss N K (i-d) ≤ K := by
  let T := J.filter (fun i => i-d∈Ico (N-K) N)
  have h : T.card ≤ (Ico (N-(K:ℤ)) N).card := by
    apply card_le_card_of_injOn (fun i : ℤ => i-d)
    · intro i hi
      exact (mem_filter.mp hi).2
    · intro i hi j hj eq
      exact sub_left_inj.mp eq
  have cnt : (Ico (N-(K:ℤ)) N).card=K := by simp [Int.card_Ico]
  rw [cnt] at h
  calc
    _ = (T.card:ℝ) := by simp [T,loss,bit]
    _ ≤ _ := by exact_mod_cast h

theorem complement_bound {A B : Finset ℤ} {N : ℤ} {L K : ℕ} (hL : 0<L) (hK : 0<K)
    (disj : Disjoint A B) (part : A∪B = Ico 0 (N*L)) {j : ℤ} (hj : j∈Ico 0 N) :
    1 ≤ weight A (j*(L:ℤ)) (K*L)+weight B (j*(L:ℤ)) (K*L)+loss N K j := by
  by_cases h : j∈Ico (N-K) N
  · simp only [loss,bit,if_pos h]
    linarith [(weight_mem A (j*(L:ℤ)) (K*L)).1,(weight_mem B (j*(L:ℤ)) (K*L)).1]
  · have l := (mem_Ico.mp hj).1
    have r := (mem_Ico.mp hj).2
    have ij : j+K≤N := by simp only [mem_Ico,not_and] at h; omega
    rw [interior hL hK disj part l ij]
    simp [loss,bit,h]

theorem mass_error {A B : Finset ℤ} {n L K : ℕ} (hL : 0<L) (hK : 0<K)
    (disj : Disjoint A B) (part : A∪B=Ico 0 ((2*(n:ℤ))*L))
    (ha : A.card=n*L) (hb : B.card=n*L) :
    |(∑ i∈Ico 0 (2*(n:ℤ)),weight A (i*(L:ℤ)) (K*L))-(n:ℝ)| ≤ K := by
  let J := Ico 0 (2*(n:ℤ))
  have un (X : Finset ℤ) (hx : X.card=n*L) :
      ∑ i∈J,weight X (i*(L:ℤ)) (K*L) ≤ n := by
    simpa only [hx,Nat.cast_mul,mul_div_cancel_right₀ _ (by exact_mod_cast hL.ne' : (L:ℝ)≠0)] using
      total_weight X J hL hK
  have cover := sum_le_sum (s:=J) (f:=fun _ => (1:ℝ))
    (fun i hi => complement_bound hL hK disj part hi)
  have cnt : J.card=2*n := by simp [J,Int.card_Ico]; omega
  simp only [sum_add_distrib,sum_const,cnt,nsmul_eq_mul,mul_one,Nat.cast_mul,Nat.cast_ofNat] at cover
  have loss' := total_loss J (2*(n:ℤ)) 0 K
  simp only [sub_zero] at loss'
  change |(∑ i∈J,weight A (i*(L:ℤ)) (K*L))-(n:ℝ)| ≤ K
  rw [abs_of_nonpos (sub_nonpos.mpr (un A ha))]
  linarith [un B hb]

theorem coarse_edge_bound {A B J : Finset ℤ} {N d : ℤ} {L K : ℕ} (hL : 0<L) (hK : 0<K)
    (disj : Disjoint A B) (part : A∪B=Ico 0 (N*L)) (valid : ∀ i∈J,i-d∈Ico 0 N)
    (D : ℝ) (bound : ∀ k : ℤ,(Overlap A B k:ℝ) ≤ D) :
    ∑ i∈J,weight A (i*(L:ℤ)) (K*L)*(1-weight A ((i-d)*(L:ℤ)) (K*L))
      ≤ D/L+2*J.card/K+K := by
  let p := fun i : ℤ => weight A (i*(L:ℤ)) (K*L)
  let q := fun i : ℤ => weight B (i*(L:ℤ)) (K*L)
  have h : ∑ i∈J,p i*(1-p (i-d)) ≤ ∑ i∈J,(p i*q (i-d)+loss N K (i-d)) := by
    apply sum_le_sum
    intro i hi
    have c := complement_bound hL hK disj part (valid i hi)
    change 1 ≤ p (i-d)+q (i-d)+loss N K (i-d) at c
    have l : 0 ≤ loss N K (i-d) := (bit_mem _ _).1
    have pos : 0 ≤ p i := (weight_mem _ _ _).1
    have cap : p i ≤ 1 := (weight_mem _ _ _).2
    nlinarith only [mul_le_mul_of_nonneg_left c pos,mul_le_mul_of_nonneg_right cap l]
  rw [sum_add_distrib] at h
  exact h.trans (add_le_add (uniform_lag A B J d hL hK D bound) (total_loss J N d K))

end Erdos36BoundaryDeficit
