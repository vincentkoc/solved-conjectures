import Green51ReciprocalSemiprimeTail

/-! # Decomposing the ordered two-prime sample by its four forced failures -/

open scoped Pointwise

namespace Green51SemiprimeReadouts

open Finset Green51PrimeTupleSpectra Green51OrdinaryPrimeSpectra
open scoped Classical BigOperators

theorem double_sample {X : ℕ} (large : 2≤X) :
    (mass X)^2*failure 2 X =
      ∑ p∈X.primesLE, ∑ q∈X.primesLE, if Captures 2 (p*q) then 0 else pairWeight (p,q) := by
  let P := ↥X.primesLE
  let f := fun (p q : P) => if Captures 2 (p.val*q.val) then (0:ℝ) else 1
  have two : failure 2 X=∑ p : P, sampleWeight X p*∑ q : P, sampleWeight X q*f p q := by
    simpa only [Green51PrimeTupleSpectra.failure,Fin.prod_univ_two,f] using
      two_test (sampleWeight X) (weight_total large) (i:=(0:Fin 2)) (j:=1) (by decide) f
  have hs := (mass_pos large).ne'
  rw [two,mul_sum]
  have eval (p q : P) : (mass X)^2*(sampleWeight X p*(sampleWeight X q*f p q))=
      if Captures 2 (p.val*q.val) then 0 else pairWeight (p.val,q.val) := by
    by_cases hit : Captures 2 (p.val*q.val)
    · simp [hit,f]
    · simp only [f,hit,if_false,mul_one,sampleWeight,pairWeight]
      field_simp
  calc
    _ = ∑ p : P, ∑ q : P, if Captures 2 (p.val*q.val) then 0 else pairWeight (p.val,q.val) := by
      apply sum_congr rfl
      intro p _
      rw [mul_sum,mul_sum]
      exact sum_congr rfl (fun q _ => eval p q)
    _ = _ := by
      let g := fun (p q : ℕ) => if Captures 2 (p*q) then (0:ℝ) else pairWeight (p,q)
      have collapse (w : ℕ→ℝ) : (∑ p : P,w p.val)=∑ p∈X.primesLE,w p := by
        simpa only [attach_eq_univ] using sum_attach X.primesLE w
      exact (sum_congr rfl (fun (p : P) _ => collapse (g p.val))).trans
        (collapse (fun p => ∑ q∈X.primesLE,g p q))

noncomputable def prime_sum (s : Finset ℕ) : ℝ := ∑ p∈s,(p:ℝ)⁻¹

theorem small_mass {X : ℕ} (big : 7≤X) : prime_sum (X.primesLE.filter (·≤7))=247/210 := by
  have eq : X.primesLE.filter (·≤7)=forbiddenPrimes := by
    ext p
    constructor
    · intro h
      obtain ⟨mem,cap⟩ := mem_filter.mp h
      exact small_prime (Nat.mem_primesLE.mp mem).2 (by omega)
    · intro h
      have cap : p≤7 := by simp [forbiddenPrimes] at h; omega
      exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨cap.trans big,(forbidden_column h).1⟩,cap⟩
  rw [eq]
  norm_num [prime_sum,forbiddenPrimes,sum_insert]

theorem point_identity {p q : ℕ} (pp : p.Prime) (qp : q.Prime) :
    (if Captures 2 (p*q) then 0 else pairWeight (p,q)) =
      (if p≤7 then (p:ℝ)⁻¹ else 0)*(q:ℝ)⁻¹+
      (p:ℝ)⁻¹*(if q≤7 then (q:ℝ)⁻¹ else 0)-
      (if p≤7 then (p:ℝ)⁻¹ else 0)*(if q≤7 then (q:ℝ)⁻¹ else 0)+
      (if 7<p ∧ 7<q ∧ ¬ Captures 2 (p*q) then pairWeight (p,q) else 0) := by
  by_cases a : p≤7
  · have bad := forbidden_split (r:=2) pp.two_le qp.two_le (forbidden_column (small_prime pp (by omega))).2.2
    by_cases b : q≤7 <;> simp [bad,a,b,not_lt_of_ge a,pairWeight]
  · by_cases b : q≤7
    · have bad := forbidden_split (r:=2) qp.two_le pp.two_le (forbidden_column (small_prime qp (by omega))).2.2
      rw [mul_comm q p] at bad
      simp [a,b,bad,not_lt_of_ge b,pairWeight]
    · by_cases hit : Captures 2 (p*q) <;> simp [a,b,lt_of_not_ge a,lt_of_not_ge b,hit]

theorem bulk_identity {X : ℕ} (big : 7≤X) :
    (mass X)^2*failure 2 X = 2*(247/210)*mass X-(247/210)^2+bulkMass X := by
  rw [double_sample (by omega : 2≤X)]
  let a := fun p : ℕ => if p≤7 then (p:ℝ)⁻¹ else 0
  let b := fun p : ℕ => (p:ℝ)⁻¹
  have sa : ∑ p∈X.primesLE,a p = 247/210 := by
    simpa [prime_sum,sum_filter,a] using small_mass big
  have sb : ∑ p∈X.primesLE,b p=mass X := rfl
  have rem : (∑ p∈X.primesLE, ∑ q∈X.primesLE, if 7<p ∧ 7<q ∧ ¬Captures 2 (p*q)
      then pairWeight (p,q) else 0)=bulkMass X := by
    unfold bulkMass bulk
    rw [sum_filter,Finset.sum_product]
  calc
    _ = ∑ p∈X.primesLE, ∑ q∈X.primesLE, (a p*b q+b p*a q-a p*a q+
          if 7<p ∧ 7<q ∧ ¬Captures 2 (p*q) then pairWeight (p,q) else 0) := by
      exact sum_congr rfl (fun p hp => sum_congr rfl fun q hq =>
        point_identity (Nat.mem_primesLE.mp hp).2 (Nat.mem_primesLE.mp hq).2)
    _ = _ := by
      simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,←sum_mul,sa,sb,rem]
      ring

end Green51SemiprimeReadouts

#print axioms Green51SemiprimeReadouts.double_sample
#print axioms Green51SemiprimeReadouts.prime_sum
#print axioms Green51SemiprimeReadouts.small_mass
#print axioms Green51SemiprimeReadouts.point_identity
#print axioms Green51SemiprimeReadouts.bulk_identity
