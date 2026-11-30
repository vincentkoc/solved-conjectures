import CunninghamJonesSuperlogarithmicBudget

/-! A superlogarithmic simultaneous irreducibility range for the Jones polynomials. -/
namespace CunninghamChain.JonesFactorCounting
open Finset Filter
open scoped Classical

private theorem aggregate {J T B : ℕ} (bound : ∀ j∈Icc 1 J, (localFactors j).card≤B) :
    (failures J T).card≤72*(Nat.log 2 T+1)*(J+2)^4*2^B := by
  let L := Nat.log 2 T+1
  let K := 72*L*(J+2)^3*2^B
  have one {j : ℕ} (mem : j∈Icc 1 J) : ((exceptional j T).image (Prod.mk j)).card≤K := by
    obtain ⟨hp,hj⟩ := mem_Icc.mp mem
    have z : 1≤L*2^B := Nat.one_le_iff_ne_zero.mpr (by dsimp [L];positivity)
    have a : 64*(j+2)^3≤64*(J+2)^3*(L*2^B) := by
      exact (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left (by omega) 3)).trans
        (Nat.le_mul_of_pos_right _ (by omega))
    have b : L*(8*(j+1))*(j+2)*2^(localFactors j).card≤L*(8*(J+2))*(J+2)*2^B := by
      gcongr
      · omega
      · decide
      · exact bound j mem
    have c : L*(8*(J+2))*(J+2)*2^B ≤ 8*L*(J+2)^3*2^B := by
      have x := Nat.le_mul_of_pos_right (L*(8*(J+2))*(J+2)*2^B) (by omega : 0<J+2)
      nlinarith only [x]
    exact card_image_le.trans ((local_mask_count hp T).trans (by change 64*(j+2)^3+L*(8*(j+1))*(j+2)*2^(localFactors j).card≤72*L*(J+2)^3*2^B;nlinarith only [a,b,c]))
  have sum := (card_biUnion_le (s:=Icc 1 J) (t:=fun j => (exceptional j T).image (Prod.mk j))).trans
    (sum_le_sum fun _ h => one h)
  change (failures J T).card≤_ at sum
  simp only [sum_const,smul_eq_mul,Nat.card_Icc] at sum
  have inc := Nat.mul_le_mul_right K (show J≤J+2 by omega)
  calc (failures J T).card ≤ J*K := by simpa using sum
       _ ≤ (J+2)*K := inc
       _ = _ := by dsimp [K,L];ring

theorem superlogarithmic_window {n : ℕ} (hn : 0<n) : ∀ᶠ T : ℕ in atTop, ∀ J : ℕ,
    4096*n*J≤Nat.log 2 T*(Nat.log 2 (Nat.log 2 T+2)+1) → (failures J T).card^n≤T := by
  filter_upwards [log_two_tendsto.eventually (uniform_local_budget hn),
    log_payment (18432^(2*n)) (9*(2*n)), eventually_ge_atTop (1:ℕ)] with T localBound pay tp
  let L := Nat.log 2 T
  let D := Nat.log 2 (L+2)+1
  intro J budget
  change 4096*n*J≤L*D at budget
  have all {j : ℕ} (h : j∈Icc 1 J) : (localFactors j).card≤L/(2*n) := by
    obtain ⟨hp,le⟩ := mem_Icc.mp h
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    rw [Nat.mul_comm]
    exact localBound j hp ((Nat.mul_le_mul_left _ le).trans budget)
  have count := aggregate (T:=T) (B:=L/(2*n)) (fun _ h => all h)
  have head : J≤L*D := (Nat.le_mul_of_pos_left J (by omega : 0<4096*n)).trans budget
  have d : D≤L+3 := by dsimp [D];have := Nat.log_le_self 2 (L+2);omega
  have size : J+2≤4*(L+1)^2 := by nlinarith only [head,Nat.mul_le_mul_left L d]
  have cost : 72*(L+1)*(J+2)^4≤18432*(L+1)^9 := by
    have cmp := Nat.mul_le_mul_left (72*(L+1)) (Nat.pow_le_pow_left size 4)
    nlinarith only [cmp]
  have paid : (72*(L+1)*(J+2)^4)^(2*n)≤T := by
    apply (Nat.pow_le_pow_left cost _).trans
    simpa only [mul_pow,← pow_mul,L] using pay
  have dyadic : (2^(L/(2*n)))^(2*n)≤T := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self L (2*n))).trans (Nat.pow_log_le_self 2 (by omega))
  have pow := Nat.pow_le_pow_left count (2*n)
  rw [mul_pow] at pow
  have finish := pow.trans (Nat.mul_le_mul paid dyadic)
  rw [show 2*n=n*2 by omega,pow_mul,← sq] at finish
  exact (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp finish

#print axioms superlogarithmic_window
end CunninghamChain.JonesFactorCounting
