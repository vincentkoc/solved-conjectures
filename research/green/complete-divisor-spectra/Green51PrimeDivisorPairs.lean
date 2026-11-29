import Green51DivisorReadouts

/-! # Factorizing and counting every possible size after adjoining one large prime -/

open scoped Pointwise

namespace Green51FullDivisorSpectra

open Finset Green51NestedRootSizes
open scoped Classical

theorem prime_pairs {a b k p : ℕ} (hp : p.Prime) (eq : a*b=k*p) :
    (∃ c, a*c=k ∧ b=c*p) ∨ (∃ c, c*b=k ∧ a=c*p) := by
  have dv : p∣a*b := eq ▸ dvd_mul_left ..
  rcases hp.dvd_mul.mp dv with ha|hb
  · obtain ⟨c,rfl⟩ := ha
    right
    refine ⟨c,Nat.eq_of_mul_eq_mul_right hp.pos ?_,mul_comm ..⟩
    simpa only [mul_comm,mul_left_comm,mul_assoc] using eq
  · obtain ⟨c,rfl⟩ := hb
    left
    refine ⟨c,Nat.eq_of_mul_eq_mul_right hp.pos ?_,mul_comm ..⟩
    simpa only [mul_comm,mul_left_comm,mul_assoc] using eq

theorem readouts_prime_product {k p : ℕ} (pos : 0<k) (hp : p.Prime) :
    readouts (k*p)=k.divisors.image (fun a => a+k/a*p) := by
  apply Subset.antisymm
  · intro v hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    have h := Nat.mul_div_cancel' (Nat.mem_divisors.mp ha).1
    rcases prime_pairs hp h with ⟨b,old,side⟩|⟨b,old,side⟩
    · have ap : 0<a := Nat.pos_of_mem_divisors ha
      exact mem_image.mpr ⟨a,Nat.mem_divisors.mpr ⟨old ▸ dvd_mul_right ..,pos.ne'⟩,by
        rw [side,←old,Nat.mul_div_cancel_left _ ap]⟩
    · let w := k*p/a
      have wp : 0<w := Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos pos hp.pos) (Nat.mem_divisors.mp ha).1)
        (Nat.pos_of_mem_divisors ha)
      have div : k/w=b := by rw [←old]; exact Nat.mul_div_cancel _ wp
      exact mem_image.mpr ⟨w,Nat.mem_divisors.mpr ⟨old ▸ dvd_mul_left ..,pos.ne'⟩,by
        change w+k/w*p=a+w
        rw [div,←side,add_comm]⟩
  · intro v hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    obtain ⟨dvd,_⟩ := Nat.mem_divisors.mp ha
    have ap := Nat.pos_of_mem_divisors ha
    have eq : k*p=a*(k/a*p) := by rw [←mul_assoc,Nat.mul_div_cancel' dvd]
    exact mem_image.mpr ⟨a,Nat.mem_divisors.mpr ⟨dvd.trans (dvd_mul_right ..),Nat.mul_ne_zero pos.ne' hp.ne_zero⟩,by
      rw [eq,Nat.mul_div_cancel_left _ ap]⟩

theorem readout_count {k p : ℕ} (pos : 0<k) (hp : p.Prime) (big : k<p) :
    (readouts (k*p)).card=k.divisors.card := by
  rw [readouts_prime_product pos hp]
  apply card_image_of_injOn
  intro a ha b hb eq
  have pa := Nat.mul_div_cancel' (Nat.mem_divisors.mp ha).1
  have pb := Nat.mul_div_cancel' (Nat.mem_divisors.mp hb).1
  have prod : a*(k/a*p)=b*(k/b*p) := by rw [←mul_assoc,pa,←mul_assoc,pb]
  rcases factors_eq_or_swap eq prod with ⟨ok,_⟩|⟨bad,_⟩
  · exact ok
  · have ub := Nat.le_of_dvd pos (Nat.mem_divisors.mp ha).1
    have bp : 0<k/b := Nat.div_pos (Nat.le_of_dvd pos (Nat.mem_divisors.mp hb).1) (Nat.pos_of_mem_divisors hb)
    have bottom : p≤k/b*p := Nat.le_mul_of_pos_left _ bp
    omega

end Green51FullDivisorSpectra

#print axioms Green51FullDivisorSpectra.prime_pairs
#print axioms Green51FullDivisorSpectra.readouts_prime_product
#print axioms Green51FullDivisorSpectra.readout_count
