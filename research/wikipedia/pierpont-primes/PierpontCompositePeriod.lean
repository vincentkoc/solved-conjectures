import PierpontPrescribedPatterns

/-! An effective period for an entire prescribed prime-free exponent pattern. -/
namespace PierpontPrime.FactorWindows
open Finset

theorem composite_period {ι : Type*} [Fintype ι] (a b : ι → ℕ) :
    ∃ L : ℕ, 0<L ∧ L ≤ ∏ i, 2^(a i+1)*3^(b i+1) ∧
      ∀ i (u v : ℕ), 0<u → 0<v →
        ¬ IsPierpontPrime (value (a i+1+L*u) (b i+1+L*v)) := by
  classical
  let w (i : ι) := value (a i+1) (b i+1)
  let L := ∏ i, (w i).totient
  have big (i : ι) : 1<w i := by simp [w,value]
  have pos : 0<L := prod_pos fun i _ => Nat.totient_pos.mpr (Nat.zero_lt_one.trans (big i))
  refine ⟨L,pos,prod_le_prod' (fun i _ => ?_),?_⟩
  · have h := Nat.totient_lt (w i) (big i)
    exact Nat.le_of_lt_succ h
  · intro i u v hu hv hp
    have p := hp.1
    have d : (w i).totient ∣ L := Finset.dvd_prod_of_mem _ (mem_univ i)
    have cong := two_periods (a:=a i+1) (b:=b i+1) (value_coprime (a i) (b i))
      (dvd_mul_of_dvd_left d u) (dvd_mul_of_dvd_left d v)
    have div := (cong.dvd_iff (dvd_refl (w i))).mpr (dvd_refl _)
    have lt := value_shift_lt (a i+1) (b i+1) L pos
    have le : value (a i+1+L) (b i+1+L) ≤ value (a i+1+L*u) (b i+1+L*v) := by
      unfold value
      gcongr <;> first | decide | exact Nat.le_mul_of_pos_right _ hu | exact Nat.le_mul_of_pos_right _ hv
    rcases (Nat.dvd_prime p).mp div with one|eq
    · exact (Nat.ne_of_gt (big i)) one
    · exact (Nat.ne_of_lt (lt.trans_le le)) eq

theorem next_translate (A L : ℕ) (pos : 0<L) :
    ∃ t : ℕ, 0<t ∧ A < 1+L*t ∧ 1+L*t ≤ A+L+1 := by
  refine ⟨A/L+1,Nat.succ_pos _,?_,?_⟩ <;> rw [Nat.mul_add,Nat.mul_one]
  · have h := Nat.mod_lt A pos
    have e := Nat.mod_add_div A L
    omega
  · have e := Nat.mod_add_div A L
    omega

#print axioms PierpontPrime.FactorWindows.composite_period
#print axioms PierpontPrime.FactorWindows.next_translate

end PierpontPrime.FactorWindows
