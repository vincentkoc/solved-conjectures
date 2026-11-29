import HosoyaShiftedUnitCounts
import HosoyaRoughCofactorMass

/-! A simultaneous unit sieve for a finite set of translates. -/
namespace Arxiv.«2211.10788».JointPrimeGcd
open Finset Filter Real PrimeGcdAtoms IndexDivisors
open scoped Classical
noncomputable section

def allowed (C : Finset ℕ) (M : ℕ) := (range M).filter fun a => ∀ c∈C,(a+c).Coprime M

theorem allowed_prime (C : Finset ℕ) {q : ℕ} (qp : q.Prime) : q-C.card≤(allowed C q).card := by
  let _ : NeZero q := ⟨qp.ne_zero⟩
  let bad := C.image (fun c : ℕ => (-(c:ZMod q)).val)
  have cover : range q⊆allowed C q∪bad := by
    intro a ha
    by_cases hit : a∈bad
    · exact mem_union_right _ hit
    apply mem_union_left _ (mem_filter.mpr ⟨ha,?_⟩)
    intro c hc
    apply (qp.coprime_iff_not_dvd.mpr ?_).symm
    intro dv
    have z := (ZMod.natCast_eq_zero_iff (a+c) q).mpr dv
    rw [Nat.cast_add,←eq_neg_iff_add_eq_zero] at z
    have ae : a=(-(c:ZMod q)).val := by
      simpa [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp ha)] using congrArg ZMod.val z
    exact hit (mem_image.mpr ⟨c,hc,ae.symm⟩)
  have b : bad.card≤C.card := card_image_le
  have h := (card_le_card cover).trans (card_union_le ..)
  rw [card_range] at h
  omega

theorem allowed_product (C : Finset ℕ) {M N : ℕ} (mp : 0<M) (np : 0<N) (co : M.Coprime N) :
    (allowed C M).card*(allowed C N).card ≤ (allowed C (M*N)).card := by
  rw [←combine_card co (S:=allowed C M) (T:=allowed C N) (filter_subset ..) (filter_subset ..)]
  apply card_le_card
  intro v h
  obtain ⟨lt,a,ha,b,hb,e,f⟩ := combine_bounds mp np co h
  refine mem_filter.mpr ⟨mem_range.mpr lt,fun c hc => Nat.coprime_mul_iff_right.mpr ⟨?_,?_⟩⟩
  · exact (e.add_right c).gcd_eq.trans ((mem_filter.mp ha).2 c hc)
  · exact (f.add_right c).gcd_eq.trans ((mem_filter.mp hb).2 c hc)

theorem single_euler_bound {L q : ℕ} (lp : 0<L) (lt : L<q) :
    (((q:ℝ)-1)/q)^(L^2) ≤ ((q:ℝ)-L)/q := by
  have qp : 0<(q:ℝ) := by exact_mod_cast (by omega : 0<q)
  have base : 0<(q:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (by omega : (1:ℕ)<q))
  have den : 0<(q:ℝ)-L := sub_pos.mpr (by exact_mod_cast lt)
  have lower : 0≤(q:ℝ)-L-1 := by
    have h : (L:ℝ)+1≤q := by exact_mod_cast lt
    linarith
  have lreal : 1≤(L:ℝ) := by exact_mod_cast lp
  have bern := one_add_mul_le_pow (show (-2:ℝ)≤1/((q:ℝ)-1) by have h := one_div_pos.mpr base;linarith) (L^2)
  have frac : (q:ℝ)/(q-L) ≤ (q/(q-1))^(L^2) := by
    rw [show (q:ℝ)/(q-1)=1+1/(q-1) by field_simp;ring]
    apply le_trans _ bern
    rw [div_le_iff₀ den]
    push_cast
    field_simp [base.ne']
    nlinarith only [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) L) (sub_nonneg.mpr lreal)) lower]
  have rev := one_div_le_one_div_of_le (div_pos qp den) frac
  simpa only [one_div,←inv_pow,inv_div] using rev

#print axioms allowed_prime
#print axioms allowed_product
#print axioms single_euler_bound
end
end Arxiv.«2211.10788».JointPrimeGcd
