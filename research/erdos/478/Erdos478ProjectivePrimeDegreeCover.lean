import Mathlib.Algebra.IsPrimePow
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic

/-! A finite count of the exceptional degrees in the classification of
nonaffine prime-degree permutation groups. -/
namespace Erdos478.PoissonGaps
open Finset
open scoped Classical
noncomputable section

def projectiveDegree (q d : ℕ) : ℕ := ∑ i∈range d,q^i

def exceptionalDegree (n : ℕ) : Prop := n≤23 ∨
  ∃ q d : ℕ,IsPrimePow q ∧ 2≤d ∧ projectiveDegree q d=n

def exceptionalCover (N : ℕ) : Finset ℕ :=
  range 24 ∪ (range (Nat.log 2 N+1)).image (fun m => 2^m+1) ∪
    ((range (N.sqrt+1)) ×ˢ (range (Nat.log 2 N+2))).image
      (fun z : ℕ×ℕ => projectiveDegree z.1 z.2)

theorem power_le_degree (q d i : ℕ) (hi : i<d) : q^i≤projectiveDegree q d := by
  apply single_le_sum (f:=fun j => q^j) (fun _ _ => Nat.zero_le _)
  exact mem_range.mpr hi

theorem covers_exceptional {N n : ℕ} (pn : n.Prime) (hn : n≤N) (bad : exceptionalDegree n) :
    n∈exceptionalCover N := by
  rcases bad with little|⟨q,d,power,hd,eq⟩
  · exact mem_union_left _ (mem_union_left _ (mem_range.mpr (by omega)))
  obtain ⟨p,e,pp,he,rfl⟩ := (isPrimePow_nat_iff _).mp power
  have q2 : 2≤p^e := le_trans pp.two_le (Nat.le_self_pow (by omega) _)
  by_cases two : d=2
  · subst d
    have shape : p^e+1=n := by simpa [projectiveDegree,Finset.sum_range_succ,Nat.add_comm] using eq
    have odd := pn.odd_of_ne_two (by omega)
    have ev : 2∣p^e := by obtain ⟨w,hw⟩ := odd; exact ⟨w,by omega⟩
    have dv := Nat.prime_two.dvd_of_dvd_pow ev
    have id := (Nat.dvd_prime pp).mp dv
    have peq : p=2 := by omega
    subst p
    apply mem_union_left _
    apply mem_union_right _
    exact mem_image.mpr ⟨e,mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) (by omega))),shape⟩
  · have three : 2<d := by omega
    have sq : (p^e)^2≤N := (power_le_degree _ _ _ three).trans (eq ▸ hn)
    have lg : 2^(d-1)≤N := (Nat.pow_le_pow_left q2 _).trans
      ((power_le_degree _ _ _ (by omega : d-1<d)).trans (eq ▸ hn))
    have b := Nat.le_log_of_pow_le (by decide : 1<2) lg
    apply mem_union_right _
    exact mem_image.mpr ⟨(p^e,d),mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_sqrt'.mpr sq)),
      mem_range.mpr (by omega)⟩,eq⟩

theorem exceptional_prime_count (N : ℕ) :
    (N.primesLE.filter exceptionalDegree).card≤24+(Nat.log 2 N+1)+(N.sqrt+1)*(Nat.log 2 N+2) := by
  have sub : N.primesLE.filter exceptionalDegree⊆exceptionalCover N := fun _ h =>
    covers_exceptional (Nat.prime_of_mem_primesLE (mem_filter.mp h).1)
      (Nat.le_of_mem_primesLE (mem_filter.mp h).1) (mem_filter.mp h).2
  refine (card_le_card sub).trans ?_
  unfold exceptionalCover
  calc
    _ ≤ _ := card_union_le _ _
    _ ≤ _ := Nat.add_le_add (card_union_le _ _) card_image_le
    _ ≤ _ := by simpa using Nat.add_le_add_right (Nat.add_le_add_left (card_image_le
      (f:=fun m : ℕ => 2^m+1) (s:=range (Nat.log 2 N+1))) 24) ((N.sqrt+1)*(Nat.log 2 N+2))
#print axioms covers_exceptional
#print axioms exceptional_prime_count
end
end Erdos478.PoissonGaps
