import Erdos478BucketedFactorialEnergy
import Erdos478ModulusCollisionSieve
import Erdos478IndexGapDivisors
import Mathlib.Data.Nat.Sqrt

/-! # Uniform finite bounds for failures to recover an index from its two residues -/
namespace Erdos478.ModularDecoding
open Finset
noncomputable section

def gapDivisors (h : ℕ) := (range h).sup (fun d => d.divisors.card)

def indexLoss (p b h m : ℕ) :=
  h-((Ico b (b+h)).image (tagged (fun n => n.factorial%p) m)).card

theorem gapDivisors_power (h k : ℕ) (hh : 0<h) :
    gapDivisors h^k≤divisorFee k^(2^k)*h := by
  obtain ⟨n,hn,eq⟩ := exists_mem_eq_sup (range h) (nonempty_range_iff.mpr hh.ne') (fun d => d.divisors.card)
  rw [gapDivisors,eq]
  by_cases nz : n=0
  · subst n
    by_cases kz : k=0
    · subst k;simp [divisorFee];omega
    · simp [kz]
  · exact (gap_divisor_power k n nz).trans (Nat.mul_le_mul_left _ (mem_range.mp hn).le)

theorem interval_repeats {p b h : ℕ} (hp : p.Prime) (pos : 0<b) (fit : b+h≤p) (hh : 0<h) :
    (repeats (Ico b (b+h)) (fun n => n.factorial%p)).card≤5*h*h.sqrt := by
  let K := h.sqrt+1
  have hK : 0<K := Nat.succ_pos _
  have root := Nat.sqrt_le' h
  have nonzero := Nat.sqrt_pos.mpr hh
  have small : h/K+1≤K := Nat.div_lt_iff_lt_mul hK |>.mpr (Nat.lt_succ_sqrt h)
  have scale : K≤2*h.sqrt := by dsimp [K];omega
  have sq : K^2≤4*h := by nlinarith only [Nat.pow_le_pow_left scale 2,root]
  have bound := factorial_energy_buckets hp pos fit hK
  rw [agreement_count] at bound
  have total : (h/K+1)*(h+K^2)≤10*h*h.sqrt := by
    calc _ ≤ (2*h.sqrt)*(5*h) := Nat.mul_le_mul (small.trans scale) (by omega)
         _ = _ := by ring
  rw [show 10*h*h.sqrt=2*(5*h*h.sqrt) by ring] at total
  omega

theorem interval_tagged_pairs {p b h : ℕ} (hp : p.Prime) (pos : 0<b) (fit : b+h≤p) (hh : 0<h)
    (M : Finset ℕ) :
    (∑ m∈M,(repeats (Ico b (b+h)) (tagged (fun n => n.factorial%p) m)).card) ≤
      5*h*h.sqrt*gapDivisors h := by
  let I := Ico b (b+h)
  let f (n : ℕ) := n.factorial%p
  have cap (e : ℕ × ℕ) (he : e∈repeats I f) :
      (M.filter (fun m => m∣e.2-e.1)).card≤gapDivisors h := by
    obtain ⟨mem,lt,_⟩ := mem_filter.mp he
    obtain ⟨a,c⟩ := mem_product.mp mem
    have lo := (mem_Ico.mp a).1
    have hi := (mem_Ico.mp c).2
    have sub : (M.filter fun m => m∣e.2-e.1)⊆(e.2-e.1).divisors := fun m hm =>
      Nat.mem_divisors.mpr ⟨(mem_filter.mp hm).2,Nat.sub_ne_zero_of_lt lt⟩
    exact (card_le_card sub).trans (le_sup (f:=fun d : ℕ => d.divisors.card) (mem_range.mpr (by omega : e.2-e.1<h)))
  rw [modular_pair_sum]
  have bound := sum_le_sum cap
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at bound
  exact bound.trans (Nat.mul_le_mul_right _ (interval_repeats hp pos fit hh))

/-- The sum is over arbitrary distinct moduli, and repeated indices are charged by their actual gap. -/
theorem interval_modulus_budget {p b h : ℕ} (hp : p.Prime) (pos : 0<b) (fit : b+h≤p) (hh : 0<h)
    (M : Finset ℕ) :
    (∑ m∈M,indexLoss p b h m)≤5*h*h.sqrt*gapDivisors h := by
  have loss (m : ℕ) (_hm : m∈M) : indexLoss p b h m≤
      (repeats (Ico b (b+h)) (tagged (fun n => n.factorial%p) m)).card := by
    simpa only [indexLoss,Nat.card_Ico,Nat.add_sub_cancel_left] using
      loss_le_repeats (Ico b (b+h)) (tagged (fun n => n.factorial%p) m)
  exact (sum_le_sum loss).trans (interval_tagged_pairs hp pos fit hh M)

#print axioms interval_tagged_pairs
#print axioms gapDivisors_power
#print axioms interval_repeats
#print axioms interval_modulus_budget
end
end Erdos478.ModularDecoding
