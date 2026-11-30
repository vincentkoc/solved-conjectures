import Green18PrimitiveMapFibre

/-! # Counting the directions divisible by a prime divisor of the modulus -/

namespace Green18GridPrimeSieve

open Finset Fintype Green18CommutingGridMaps Green18PrimitiveMapFibre

variable {N : ℕ} [NeZero N]

def multiples (N m p : ℕ) [NeZero N] : Finset (Grid N m) := by
  classical
  exact univ.filter (fun d => ∀ i, p ∣ (d i).val)

theorem multiple_le (m : ℕ) {p : ℕ} (hp : p ∈ N.primeFactors) :
    (multiples N m p).card ≤ (N / p)^m := by
  classical
  have pp := Nat.prime_of_mem_primeFactors hp
  have div := (Nat.mem_primeFactors.mp hp).2.1
  let encode (d : ↥(multiples N m p)) (i : Fin m) : Fin (N/p) :=
    ⟨(d.1 i).val / p, (Nat.div_lt_iff_lt_mul pp.pos).mpr (by simpa only [Nat.div_mul_cancel div] using (d.1 i).val_lt)⟩
  have inj : Function.Injective encode := by
    intro d e h
    apply Subtype.ext
    funext i
    apply ZMod.val_injective
    have h' := congrArg (fun v : Fin m → Fin (N/p) => (v i).val * p) h
    change (d.1 i).val / p * p = (e.1 i).val / p * p at h'
    have da : ∀ j, p ∣ (d.1 j).val := (mem_filter.mp d.2).2
    have ea : ∀ j, p ∣ (e.1 j).val := (mem_filter.mp e.2).2
    simpa only [Nat.div_mul_cancel (da i),Nat.div_mul_cancel (ea i)] using h'
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] using Fintype.card_le_of_injective encode inj

noncomputable def exceptional (N r : ℕ) [NeZero N] : Finset (Grid N (r+1)) := by
  classical
  exact univ.filter fun d => ¬ Primitive d

theorem exceptional_le (r : ℕ) : (exceptional N r).card ≤ ∑ p ∈ N.primeFactors, (N/p)^(r+1) := by
  classical
  let S := N.primeFactors.biUnion (fun p => multiples N (r+1) p)
  have cover : exceptional N r ⊆ S := by
    intro d hd
    have h : ¬ Primitive d := (mem_filter.mp hd).2
    unfold Primitive at h
    push Not at h
    obtain ⟨p,hp,hw⟩ := h
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨mem_univ _,hw⟩⟩
  exact (card_le_card cover).trans ((card_biUnion_le).trans (sum_le_sum (fun p hp => multiple_le _ hp)))

theorem reciprocal_squares (M : ℕ) :
    (∑ j ∈ range M, (1:ℝ) / ((j:ℝ)+2)^2) ≤ 1-1/((M:ℝ)+1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ]
    push_cast
    apply (add_le_add ih (le_refl _)).trans
    have h : 0 < (M:ℝ)+1 := by positivity
    have h' : 0 < (M:ℝ)+2 := by positivity
    rw [show (M:ℝ)+1+1=(M:ℝ)+2 by ring]
    field_simp
    nlinarith

theorem prime_squares (N : ℕ) : (∑ p ∈ N.primeFactors, (1:ℝ)/(p:ℝ)^2) ≤ 1 := by
  classical
  let S := N.primeFactors.image (fun p => p-2)
  have sub : S ⊆ range N := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    have := Nat.le_of_mem_primeFactors hp
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    exact mem_range.mpr (by omega)
  calc
    _ = ∑ i ∈ S, (1:ℝ)/((i:ℝ)+2)^2 := by
      rw [show S=N.primeFactors.image (fun p => p-2) from rfl, sum_image (by
        intro a ha b hb he
        have := (Nat.prime_of_mem_primeFactors ha).two_le
        have := (Nat.prime_of_mem_primeFactors hb).two_le
        change a-2=b-2 at he
        omega)]
      apply Finset.sum_congr rfl
      intro p hp
      rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).two_le]
      norm_num
    _ ≤ ∑ j ∈ range N, (1:ℝ)/((j:ℝ)+2)^2 :=
      sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
    _ ≤ 1 := (reciprocal_squares N).trans (sub_le_self _ (by positivity))

theorem uniform (l : ℕ) :
    ((exceptional N (l+1)).card : ℝ) * 2^l ≤ (N:ℝ)^(l+2) := by
  have h : ((exceptional N (l+1)).card : ℝ) ≤ ∑ p ∈ N.primeFactors, (↑(N/p) : ℝ)^(l+2) := by
    exact_mod_cast exceptional_le (N := N) (l+1)
  calc
    _ ≤ (∑ p ∈ N.primeFactors, (↑(N/p) : ℝ)^(l+2)) * 2^l := mul_le_mul_of_nonneg_right h (by positivity)
    _ = ∑ p ∈ N.primeFactors, (↑(N/p):ℝ)^(l+2) * 2^l := sum_mul ..
    _ ≤ ∑ p ∈ N.primeFactors, (N:ℝ)^(l+2) * (1/(p:ℝ)^2) := by
      apply Finset.sum_le_sum
      intro p hp
      have pp := Nat.prime_of_mem_primeFactors hp
      have pos : (0:ℝ)<p := by exact_mod_cast pp.pos
      have large : (2:ℝ)^l ≤ (p:ℝ)^l := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast pp.two_le) l
      rw [Nat.cast_div (Nat.mem_primeFactors.mp hp).2.1 pos.ne', div_pow]
      apply (mul_le_mul_of_nonneg_left large (by positivity)).trans
      rw [pow_add (p:ℝ)]
      field_simp
      rfl
    _ = (N:ℝ)^(l+2) * (∑ p ∈ N.primeFactors, (1:ℝ)/(p:ℝ)^2) := (mul_sum ..).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_left (prime_squares N) (by positivity)).trans_eq (mul_one _)

end Green18GridPrimeSieve

#print axioms Green18GridPrimeSieve.exceptional_le
#print axioms Green18GridPrimeSieve.reciprocal_squares
#print axioms Green18GridPrimeSieve.uniform
