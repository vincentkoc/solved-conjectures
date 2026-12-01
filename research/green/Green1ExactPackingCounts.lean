import Green1TowerLanguagePacking

/-! Exact optimum for every length, including the four boundary corrections. -/

open Green1DyadicWindowTransfers Green1StateProfiles Green1DyadicBoundaryStates Green1FourLayerMaxima
open Green1TowerLanguagePacking

namespace Green1ExactPackingCounts

def tailBonus (r : ℕ) : ℕ := if r<2 then 3 else if r=2 then 5 else 6

def number : ℕ → ℕ
  | 0 => 0
  | k+1 => 5*(k/4)+tailBonus (k%4)

theorem four_more (n : ℕ) : number (n+1+4) = number (n+1)+5 := by
  change 5*((n+4)/4)+tailBonus ((n+4)%4) = 5*(n/4)+tailBonus (n%4)+5
  rw [show (n+4)/4=n/4+1 by omega, show (n+4)%4=n%4 by omega]
  omega

theorem exact_score (n : ℕ) : maximum n = number n+1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n<13
    · rw [initial_max small]
      have e : ∀ i : Fin 13, sizes[i.val]?.getD 0=number i.val := by decide +kernel
      rw [e ⟨n,small⟩]
    · let t := n-13
      have eqn : n=9+t+4 := by dsimp [t]; omega
      have h0 := ih (9+t) (by omega)
      have e : number (9+t+4)=number (9+t)+5 := by
        simpa only [show 9+t=8+t+1 by omega] using four_more (8+t)
      rw [eqn,maximum_period,h0,e]
      simp [lift,Nat.add_right_comm]

theorem feasible_bound (w : List Digit) (hw : Legal w) : size w ≤ number w.length := by
  have h := (upper_word w hw).trans (score_le w.length (front w))
  rw [exact_score] at h
  omega

theorem word_witness (n : ℕ) : ∃ w : List Digit, w.length=n ∧ Legal w ∧ size w=number n := by
  obtain ⟨t,ht⟩ := maximum_mem n
  rw [exact_score] at ht
  obtain ⟨w,hl,hw,_,hs⟩ := attaining n t (by omega)
  exact ⟨w,hl,hw,by omega⟩

theorem rounding (n : ℕ) : 5*n ≤ 4*number n ∧ 4*number n ≤ 5*n+7 := by
  cases n with
  | zero => decide
  | succ n =>
    change 5*(n+1) ≤ 4*(5*(n/4)+tailBonus (n%4)) ∧ 4*(5*(n/4)+tailBonus (n%4)) ≤ 5*(n+1)+7
    unfold tailBonus
    split_ifs <;> omega

end Green1ExactPackingCounts
