import CunninghamJonesCubicRootRange

/-! Packing every exceptional parameter-degree pair by its odd degree and dyadic scale. -/
namespace CunninghamChain.JonesRootLifts
open Finset
open scoped Classical

def band (T t : ℕ) := Nat.log 2 (T/t)

theorem band_bounds {T t : ℕ} (tp : 0<t) (ht : t≤T) :
    2^(band T t)*t≤T ∧ T<2^(band T t+1)*t := by
  have quotient : 0<T/t := Nat.div_pos ht tp
  exact ⟨(Nat.le_div_iff_mul_le tp).mp (Nat.pow_log_le_self 2 quotient.ne'),
    (Nat.div_lt_iff_lt_mul tp).mp (Nat.lt_pow_succ_log_self (by decide) _)⟩

def pack (T : ℕ) (v : ℕ×ℕ) : ℕ×ℕ := (v.2*2^(band T v.1/3),band T v.1%3)

private theorem odd_part_scale {j k : ℕ} (odd : Odd j) :
    (j*2^k).factorization 2=k := by
  rw [Nat.factorization_mul odd.pos.ne' (pow_ne_zero _ (by decide)),Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two,Nat.factorization_eq_zero_of_not_dvd odd.not_two_dvd_nat,
    zero_add]

private theorem band_unique {T s t j : ℕ} (as' : Extra s j) (at' : Extra t j)
    (hs : s ≤ T) (ht : t≤T) (same : band T s=band T t) : ¬ s<t := by
  intro st
  have jump := parameter_separation as'.parameter as'.odd at'.odd st
    (by have := as'.degree;omega) as'.hit at'.hit
  have upper := (band_bounds (by have := as'.parameter;omega) hs).2
  have lower := (band_bounds (by have := at'.parameter;omega) ht).1
  rw [←same] at lower
  rw [pow_succ] at upper
  have double : 2*s≤t := by have := as'.degree;nlinarith only [jump,Nat.mul_le_mul_right (s+1) this]
  have h := Nat.mul_le_mul_left (2^(band T s)) double
  nlinarith only [h,lower,upper]

noncomputable def pairs (T : ℕ) : Finset (ℕ×ℕ) :=
  ((range (T+1)) ×ˢ (range (T+1))).filter fun v => Extra v.1 v.2

theorem mem_pairs {T t j : ℕ} : (t,j)∈pairs T ↔ t≤T ∧ Extra t j := by
  simp only [pairs,mem_filter,mem_product,mem_range,Nat.lt_succ_iff]
  constructor
  · rintro ⟨⟨a,_⟩,h⟩;exact ⟨a,h⟩
  · rintro ⟨a,h⟩
    have q := h.quadratic
    exact ⟨⟨a,by nlinarith only [q,a,Nat.zero_le (j^2)]⟩,h⟩

theorem pack_injective (T : ℕ) : ((pairs T : Finset _):Set _).InjOn (pack T) := by
  rintro ⟨s,j⟩ hs ⟨t,k⟩ ht same
  obtain ⟨ls,as'⟩ := mem_pairs.mp hs
  obtain ⟨lt,at'⟩ := mem_pairs.mp ht
  have eq₁ : j*2^(band T s/3)=k*2^(band T t/3) := congrArg Prod.fst same
  have eq₂ : band T s%3=band T t%3 := congrArg Prod.snd same
  have eq₃ := congrArg (fun m : ℕ => m.factorization 2) eq₁
  change (j*2^(band T s/3)).factorization 2=(k*2^(band T t/3)).factorization 2 at eq₃
  rw [odd_part_scale as'.degree_odd,odd_part_scale at'.degree_odd] at eq₃
  have bandEq : band T s=band T t := by omega
  rw [bandEq] at eq₁
  obtain rfl : j=k := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) eq₁
  have a := band_unique as' at' ls lt bandEq
  have b := band_unique at' as' lt ls bandEq.symm
  obtain rfl : s=t := by omega
  rfl

theorem pack_size {T t j : ℕ} (mem : (t,j)∈pairs T) :
    ((pack T (t,j)).1)^3 ≤ 8*bits T*T := by
  obtain ⟨le,h⟩ := mem_pairs.mp mem
  have q := h.quadratic
  have jt : j≤T := by nlinarith only [q,le,Nat.zero_le (j^2)]
  have bd : bits j≤bits T := Nat.succ_le_succ (Nat.log_mono_right (by
    dsimp [scale];omega))
  let b := band T t
  have budget : 2^b*t≤T := (band_bounds (by have := h.parameter;omega) le).1
  have shrink : (2^(b/3))^3≤2^b := by
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  change (j*2^(b/3))^3≤_
  rw [mul_pow]
  calc
    _ ≤ (8*bits j*t)*2^b := Nat.mul_le_mul (cubic_root_range h) shrink
    _ = 8*bits j*(2^b*t) := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left 8 bd) budget

theorem pair_count {T K : ℕ} (budget : 8*bits T*T≤K^3) : (pairs T).card≤3*(K+1) := by
  have inj := card_le_card_of_injOn (t:=(range (K+1)) ×ˢ range 3) (pack T) (by
    rintro ⟨t,j⟩ mem
    have val := (pack_size mem).trans budget
    have bound : (pack T (t,j)).1≤K := by
      by_contra! gt
      exact (not_lt_of_ge val) (Nat.pow_lt_pow_left gt (by decide))
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le bound),
      mem_range.mpr (Nat.mod_lt _ (by decide))⟩) (pack_injective T)
  simpa only [card_product,card_range,mul_comm (K+1) 3] using inj

#print axioms pack_injective
#print axioms pack_size
#print axioms pair_count
end CunninghamChain.JonesRootLifts
