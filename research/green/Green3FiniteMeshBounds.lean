import Mathlib

/-! # Truncated geometric weights of a finite three-prefix matching -/

namespace Green3FiniteMeshBounds

open Finset

theorem largest_weights (A : Finset ℕ) {q : ℝ} (hq : 0≤q) (h1 : q≤1) :
    ∑ j∈A,q^j ≤ ∑ j∈range A.card,q^j := by
  induction A using Finset.induction_on_max with
  | empty => simp
  | insert m A hm ih =>
    have sub : A ⊆ range m := fun i hi => mem_range.mpr (hm i hi)
    have le : A.card ≤ m := by simpa using card_le_card sub
    have ne : m∉A := fun hi => lt_irrefl m (hm m hi)
    rw [sum_insert ne,card_insert_of_notMem ne,sum_range_succ,add_comm (q^m)]
    exact add_le_add ih (pow_le_pow_of_le_one hq h1 le)

theorem matched {ι : Type*} [Fintype ι] (f : ι → ℕ) (hf : Function.Injective f)
    {q : ℝ} (hq : 0<q) (h1 : q<1) :
    (1-q)*(∑ z,q^(f z)) ≤ 1-q^(Fintype.card ι) := by
  classical
  let S := univ.image f
  have e : (∑ z,q^(f z))=∑ i∈S,q^i := (sum_image hf.injOn).symm
  have card : S.card=Fintype.card ι := by simpa only [S,card_image_of_injective _ hf,card_univ]
  rw [e,←card,←mul_neg_geom_sum]
  exact mul_le_mul_of_nonneg_left (largest_weights S hq.le h1.le) (sub_nonneg.mpr h1.le)

theorem shifted (T : Finset ℕ) (a : ℕ) (ha : ∀ j∈T, a≤j)
    (f : T ⊕ (T ⊕ T) → ℕ) (hf : Function.Injective f)
    (room : ∀ z : T, f (.inl z)≤z.val+a ∧ f (.inr (.inl z))≤z.val ∧
      f (.inr (.inr z))≤z.val-a)
    {q : ℝ} (hq : 0<q) (h1 : q<1) :
    (q^a+1+(q^a)⁻¹)*((1-q)*∑ j∈T,q^j) ≤ 1-q^(3*T.card) := by
  let w : T ⊕ (T ⊕ T) → ℕ := Sum.elim (fun z => z.val+a)
    (Sum.elim (fun z => z.val) (fun z => z.val-a))
  have place (z) : f z ≤ w z := by
    rcases z with z|z|z
    · exact (room z).1
    · exact (room z).2.1
    · exact (room z).2.2
  have cmp := sum_le_sum (s := univ) (fun z _ =>
    pow_le_pow_of_le_one hq.le h1.le (place z))
  have lim := (mul_le_mul_of_nonneg_left cmp (sub_nonneg.mpr h1.le)).trans (matched f hf hq h1)
  have qa : 0<q^a := pow_pos hq _
  have sub (z : T) : q^(z.val-a) = q^z.val*(q^a)⁻¹ := by
    rw [← div_eq_mul_inv,eq_div_iff qa.ne',←pow_add,Nat.sub_add_cancel (ha z.val z.property)]
  have ts : (∑ z : T,q^z.val)=∑ j∈T,q^j := sum_attach T _
  have e : (∑ z,q^(w z))=(q^a+1+(q^a)⁻¹)*(∑ j∈T,q^j) := by
    simp only [Fintype.sum_sum_type,w,Sum.elim_inl,Sum.elim_inr,pow_add,sub,←sum_mul,ts]
    ring
  rw [e] at lim
  simpa only [Fintype.card_sum,Fintype.card_coe,show T.card+(T.card+T.card)=3*T.card by omega,
    mul_left_comm (1-q)] using lim

end Green3FiniteMeshBounds

#print axioms Green3FiniteMeshBounds.shifted
