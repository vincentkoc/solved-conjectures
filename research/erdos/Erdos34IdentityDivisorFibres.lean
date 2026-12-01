import Erdos34IdentityProductTable
import CunninghamJonesUniformDivisors

/-! Each doubled identity sum has at most one interval for each divisor
chosen as its length. The elementary uniform divisor bound is imported from
the Cunningham-chain notebook. -/

open Finset Erdos34PermutationPrefixSums Erdos34IdentityProductTable
  CunninghamChain.JonesOrderSparsity

namespace Erdos34IdentityDivisorFibres

def peak (n : ℕ) := (range ((2*n+2)^2)).sup (fun x => x.divisors.card)

theorem peak_pow (n k : ℕ) (hk : 0<k) :
    (peak n)^k ≤ (k^k)^(2^k)*(2*n+2)^2 := by
  obtain ⟨x,hx,eq⟩ := exists_mem_eq_sup (range ((2*n+2)^2)) (by simp) (fun x => x.divisors.card)
  change ((range ((2*n+2)^2)).sup _)^k ≤ _
  rw [eq]
  by_cases h : x=0
  · simp [h,hk.ne']
  · exact (divisors_pow_bound (Nat.pos_of_ne_zero h) hk).trans
      (Nat.mul_le_mul_left _ (mem_range.mp hx).le)

def ends {m : ℕ} (x : Fin m × Fin m) : ℕ × ℕ := (x.1.val,m+x.2.val+1)

def len {m : ℕ} (x : Fin m × Fin m) := (ends x).2-(ends x).1

def value {m : ℕ} (x : Fin m × Fin m) := len x*((ends x).2+(ends x).1+1)

theorem code {m n : ℕ} (h : 2*m≤n) (x : Fin m × Fin m) :
    (value x:ℤ)∈(values (prefixSum (Equiv.refl (Fin n)))).image (fun z => 2*z) := by
  let i : Fin (n+1) := ⟨x.1.val,by omega⟩
  let j : Fin (n+1) := ⟨m+x.2.val+1,by omega⟩
  have hij : i<j := by change x.1.val < m+x.2.val+1; omega
  let f := prefixSum (Equiv.refl (Fin n))
  refine mem_image.mpr ⟨f j-f i,mem_values.mpr ⟨i,j,hij,rfl⟩,?_⟩
  have a := twice_prefix i
  have b := twice_prefix j
  change 2*(f j-f i)=(((j.val-i.val)*(j.val+i.val+1):ℕ):ℤ)
  push_cast [show i.val≤j.val from hij.le]
  dsimp only [f]
  nlinarith only [a,b]

theorem fibre {m : ℕ} (v : ℕ) :
    (univ.filter (fun x : Fin m × Fin m => value x=v)).card ≤ v.divisors.card := by
  apply card_le_card_of_injOn len
  · intro x hx
    have eq := (mem_filter.mp hx).2
    apply Nat.mem_divisors.mpr
    constructor
    · rw [←eq]; exact dvd_mul_right _ _
    · rw [←eq]
      have a : 0<len x := by dsimp [len,ends]; omega
      exact Nat.mul_ne_zero a.ne' (by dsimp [ends]; omega)
  · intro x hx y hy hl
    have eq := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    have a : 0<len x := by dsimp [len,ends]; omega
    unfold value at eq
    rw [←hl] at eq
    have b := Nat.eq_of_mul_eq_mul_left a eq
    dsimp [ends] at b
    dsimp [len,ends] at hl
    apply Prod.ext <;> apply Fin.ext <;> omega

theorem identity_lower (m n : ℕ) (h : 2*m≤n) :
    m^2 ≤ (Erdos34.consecutiveSums n (Equiv.refl _)).card*peak n := by
  let S := (univ : Finset (Fin m × Fin m)).image value
  have cap (v : ℕ) (hv : v∈S) : v.divisors.card ≤ peak n := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    apply le_sup (f:=fun z : ℕ => z.divisors.card)
    apply mem_range.mpr
    have a : len x < 2*n+2 := by dsimp [len,ends]; omega
    have b : (ends x).2+(ends x).1+1 < 2*n+2 := by dsimp [ends]; omega
    simpa only [sq,value] using Nat.mul_lt_mul_of_lt_of_lt a b
  have sz : S.card≤(Erdos34.consecutiveSums n (Equiv.refl _)).card := by
    rw [card_host]
    have im : S.image (fun x : ℕ => (x:ℤ))⊆(values (prefixSum (Equiv.refl (Fin n)))).image
        (fun z => 2*z) := by
      intro z hz
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
      obtain ⟨x,_,rfl⟩ := mem_image.mp hv
      exact code h x
    have sr := (card_le_card im).trans card_image_le
    simpa only [card_image_of_injective _ Nat.cast_injective] using sr
  calc
    m^2 = (univ : Finset (Fin m × Fin m)).card := by simp [sq]
    _ = ∑ v∈S,(univ.filter (fun x : Fin m × Fin m => value x=v)).card :=
      card_eq_sum_card_image _ _
    _ ≤ ∑ _v∈S,peak n := sum_le_sum (fun v hv => (fibre v).trans (cap v hv))
    _ = S.card*peak n := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ sz

end Erdos34IdentityDivisorFibres
