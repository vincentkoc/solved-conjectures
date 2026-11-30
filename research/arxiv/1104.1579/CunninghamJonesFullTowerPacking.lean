import CunninghamJonesFullOrderLayers
import CunninghamJonesConjugateMaskPacking

/-! At odd degrees precision one suffices. Sum the resulting bounds in one prime-power tower. -/
namespace CunninghamChain.JonesFactorCounting
open Finset
open scoped Classical
noncomputable section

def maskBudget (J T : ℕ) := 64*(Nat.log 2 T+1)*(J+2)^2

theorem full_local_count {q : ℕ} (ok : fullBase q) (e T : ℕ) :
    (exceptional (q^e) T).card ≤ maskBudget (q^e) T * 2^e := by
  let j := q^e
  let L := Nat.log 2 T+1
  have pos : 0<j := pow_pos ok.1.pos _
  have count := local_mask_count_at_precision pos (odd_precision ok.2.1.pow) T
  have factors := Nat.pow_le_pow_right (by decide : 0<2) (full_tower_factor_bound ok e)
  change 2^(localFactors j).card ≤ 2^(e+2) at factors
  rw [pow_add] at factors
  have weight : 1≤2^e := Nat.one_le_two_pow
  have log : 1≤L := by dsimp [L];omega
  have one : 1≤L*2^e := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by positivity))
  have init : initial j 1 ≤ 16*(j+2)^2 := by unfold initial crossLoss;nlinarith
  have paid := Nat.mul_le_mul_left (16*(j+2)^2) one
  have term := Nat.mul_le_mul_left (L*(8*(j+1))*(j+2)) factors
  change (exceptional j T).card ≤ initial j 1+L*(8*(j+1))*(j+2)*2^(localFactors j).card at count
  change (exceptional j T).card ≤ 64*L*(j+2)^2*2^e
  nlinarith only [count,init,paid,term,Nat.zero_le (L*(j+2)*2^e),
    Nat.zero_le (L*(j+2)^2*2^e)]

def fullBlock (q J T : ℕ) : Finset (ℕ×ℕ) :=
  (range (Nat.log q J+1)).biUnion fun e => (exceptional (q^e) T).image (Prod.mk (q^e))

theorem full_block_count {q J : ℕ} (ok : fullBase q) (pos : 0<J) (T : ℕ) :
    (fullBlock q J T).card ≤ maskBudget J T * (2*2^(Nat.log q J)) := by
  let K := maskBudget J T
  have one (e) (h : e∈range (Nat.log q J+1)) :
      ((exceptional (q^e) T).image (Prod.mk (q^e))).card ≤ K*2^e := by
    have le := (Nat.pow_le_pow_right ok.1.pos (Nat.le_of_lt_succ (mem_range.mp h))).trans
      (Nat.pow_log_le_self q pos.ne')
    apply card_image_le.trans ((full_local_count ok e T).trans ?_)
    dsimp [K,maskBudget];gcongr
  have geom (n : ℕ) : (∑ i∈range n, 2^i)+1=2^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,pow_succ];omega
  have b := (card_biUnion_le (s:=range (Nat.log q J+1))
    (t:=fun e => (exceptional (q^e) T).image (Prod.mk (q^e)))).trans (sum_le_sum one)
  rw [←mul_sum] at b
  apply b.trans (Nat.mul_le_mul_left _ ?_)
  have h := geom (Nat.log q J+1)
  rw [pow_succ] at h
  omega

theorem fourth_height_weight {q u : ℕ} (ok : fullBase q) (pos : 0<u) :
    2^(Nat.log q (u^4)) ≤ u^3 := by
  let m := Nat.log q (u^4)
  have cap : q^m≤u^4 := Nat.pow_log_le_self q (by positivity)
  have low : 3≤q := by obtain ⟨hp,hodd,_⟩:=ok;obtain ⟨k,hk⟩:=hodd;have:=hp.two_le;omega
  have base : 2^4≤q^3 := (by decide : 2^4≤3^3).trans (Nat.pow_le_pow_left low _)
  apply (Nat.pow_le_pow_iff_left (by decide : 4≠0)).mp
  calc (2^m)^4 = (2^4)^m := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
       _ ≤ (q^3)^m := Nat.pow_le_pow_left base _
       _ = (q^m)^3 := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
       _ ≤ (u^4)^3 := Nat.pow_le_pow_left cap _
       _ = (u^3)^4 := by ring

theorem large_base_weight {q u : ℕ} (large : 16≤q) (pos : 0<u) :
    2^(Nat.log q (u^4)) ≤ u := by
  let m := Nat.log q (u^4)
  have cap : q^m≤u^4 := Nat.pow_log_le_self q (by positivity)
  apply (Nat.pow_le_pow_iff_left (by decide : 4≠0)).mp
  calc (2^m)^4 = (2^4)^m := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
       _ ≤ q^m := Nat.pow_le_pow_left large _
       _ ≤ _ := cap

#print axioms full_local_count
#print axioms full_block_count
#print axioms fourth_height_weight
#print axioms large_base_weight
end
end CunninghamChain.JonesFactorCounting
