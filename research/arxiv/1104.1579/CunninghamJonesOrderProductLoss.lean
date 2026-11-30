import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic

/-! A finite product of orders differs from its least common multiple by pairwise gcd losses. -/
namespace CunninghamChain.JonesFactorCounting
open Finset
open scoped Classical

private theorem gcd_prod_divides {ι : Type*} (S : Finset ι) (f : ι→ℕ) (m : ℕ) :
    m.gcd (∏ i∈S,f i)∣∏ i∈S,m.gcd (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact (gcd_mul_dvd_mul_gcd m (f i) (S.prod f)).trans (mul_dvd_mul_left _ ih)

theorem order_product_lcm_loss {ι : Type*} (S : Finset ι) (f : ι→ℕ) {D : ℕ} (dp : 0<D) :
    (∀ i∈S,0<f i) → (∀ i∈S,∀ j∈S,i≠j → (f i).gcd (f j)≤D) →
    S.prod f≤S.lcm f*D^(S.card^2) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    intro pos pairs
    have fin := pos i (mem_insert_self ..)
    have lower := ih (fun j hj => pos j (mem_insert_of_mem hj)) (fun a ha b hb =>
      pairs a (mem_insert_of_mem ha) b (mem_insert_of_mem hb))
    have short : (f i).gcd (S.lcm f)≤D^S.card := by
      have div := (Nat.dvd_gcd (Nat.gcd_dvd_left (f i) (S.lcm f)) ((Nat.gcd_dvd_right (f i) (S.lcm f)).trans (lcm_dvd_prod S f))).trans (gcd_prod_divides S f (f i))
      have nonzero : 0<∏ j∈S,(f i).gcd (f j) := prod_pos (fun _ _ => Nat.gcd_pos_of_pos_left _ fin)
      exact (Nat.le_of_dvd nonzero div).trans (by
        simpa using prod_le_prod' (s:=S) (f:=fun j => (f i).gcd (f j)) (g:=fun _ => D)
          (fun j hj => pairs i (mem_insert_self ..) j (mem_insert_of_mem hj) (fun e => hi (e ▸ hj))))
    have height : S.card+S.card^2≤(S.card+1)^2 := by nlinarith
    rw [prod_insert hi,card_insert_of_notMem hi,lcm_insert]
    change _ ≤ (f i).lcm (S.lcm f)*D^((S.card+1)^2)
    calc
      _ ≤ f i*(S.lcm f*D^(S.card^2)) := Nat.mul_le_mul_left _ lower
      _ = (f i).lcm (S.lcm f)*((f i).gcd (S.lcm f)*D^(S.card^2)) := by
        rw [←mul_assoc,←Nat.gcd_mul_lcm (f i) (S.lcm f)];ring
      _ ≤ (f i).lcm (S.lcm f)*(D^S.card*D^(S.card^2)) := by gcongr
      _ ≤ _ := by rw [←pow_add];exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right dp height)

#print axioms order_product_lcm_loss
end CunninghamChain.JonesFactorCounting
