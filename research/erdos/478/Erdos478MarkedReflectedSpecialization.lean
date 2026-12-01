import Erdos478PrimitiveOrbitCoordinate

/-! Prepend one primitive root to the word of selected factorial roots.
The additional specialization requires one integral coordinate irrespective
of the order of the imposed congruence. -/
namespace Erdos478.CyclotomicWitness
open Polynomial Finset EffectiveResolvent ReflectedOrbit
noncomputable section
abbrev Integers := integralClosure ℤ ℂ

theorem marked_specialization {n m : ℕ} (hm : 1 < m)
    (method : RootPrimeBound) (d : Fin n → ℕ) (f : Fin n → ℤ[X])
    (a : (i : Fin n) → Fin (d i) ↪ Integers) (hf : ∀ i,(f i).map (Int.castRingHom Integers)=∏ l,(X-C (a i l)))
    (t : Word d) (U B E : ℕ) (hU : 0 < U) (hB : 0 < B) (size : ∀ i l,‖(a i l:ℂ)‖≤U)
    (degree : ∀ M : ℕ,(minpoly ℤ (wordValue (M:ℂ) (fun i ↦ (a i (t i):ℂ)))).natDegree≤E) :
    let D := m*Fintype.card (Word d)
    let V := wordBound (n+1) D U
    ∃ e ≤ m.totient*E, ∃ p ≤ method.bound e V (B*(2*V)^(D^2)), p.Prime ∧ ¬p∣B ∧
      ∃ Q : Ideal Integers,Q.IsMaximal ∧ (p:Integers)∈Q ∧
        (∃ z : ℤ,integralPoint m (by omega)-(z:Integers)∈Q) ∧ ∀ i,∃ j : ℤ,a i (t i)-(j:Integers)∈Q := by
  classical
  let inc := (integralClosure ℤ ℂ).val
  have pos : 0 < m := by omega
  let ζ := integralPoint m pos
  have primitive : IsPrimitiveRoot ζ m := primitive_integral pos
  let root : Fin m ↪ Integers := ⟨fun k ↦ ζ^k.val,fun x y h ↦ Fin.ext (primitive.pow_inj x.isLt y.isLt h)⟩
  let d' : Fin (n+1) → ℕ := Fin.cons m d
  let f' : Fin (n+1) → ℤ[X] := Fin.cons (X^m-C 1 : ℤ[X]) f
  let a' : (i : Fin (n+1)) → Fin (d' i) ↪ Integers := Fin.cases root (fun i ↦ a i)
  let t' : Word d' := Fin.cases (⟨1,hm⟩ : Fin m) (fun i ↦ t i)
  have fact : ∀ i,(f' i).map (Int.castRingHom Integers)=∏ l,(X-C (a' i l)) := by
    intro i
    refine Fin.cases ?_ (fun j ↦ hf j) i
    change (X^m-C 1 : ℤ[X]).map (Int.castRingHom Integers)=∏ i : Fin m,(X-C (ζ^i.val))
    simpa [Polynomial.map_sub] using power_factors pos primitive
  have radius : ∀ i l,‖inc (a' i l)‖≤U := by
    intro i
    refine Fin.cases ?_ (fun j ↦ size j) i
    intro l
    change ‖(torsionPoint m)^l.val‖≤U
    rw [norm_pow,(primitive_point pos).norm'_eq_one pos.ne',one_pow]
    exact_mod_cast hU
  have deg (M : ℕ) :
      (minpoly ℤ (wordValue (M:Integers) (fun i ↦ a' i (t' i)))).natDegree ≤ m.totient*E := by
    rw [←minpoly.algHom_eq inc Subtype.val_injective]
    let v (i : Fin n) : ℂ := a i (t i)
    have sum : inc (wordValue (M:Integers) (fun i ↦ a' i (t' i))) =
        torsionPoint m+(M:ℂ)*wordValue (M:ℂ) v := by
      simp only [wordValue,map_sum,map_mul,map_pow,map_natCast]
      rw [Fin.sum_univ_succ,mul_sum]
      simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ,pow_succ]
      congr 1
      · change (torsionPoint m)^1=torsionPoint m
        exact pow_one _
      · apply sum_congr rfl
        intro i _
        change (M:ℂ)^i.val*M*v i=M*((M:ℂ)^i.val*v i)
        ring
    rw [sum]
    have hz : IsIntegral ℤ (wordValue (M:ℂ) v) := IsIntegral.sum _ (fun i _ ↦
      ((isIntegral_algebraMap (x:=(M:ℤ))).pow i.val).mul (a i (t i)).property)
    have cost := single_coordinate_cost (torsionPoint m) (wordValue (M:ℂ) v) ((primitive_point pos).isIntegral pos) hz (M:ℤ)
    rw [←cyclotomic_eq_minpoly (primitive_point pos) pos,natDegree_cyclotomic] at cost
    exact (by simpa using cost.trans (Nat.mul_le_mul_left _ (degree M)))
  obtain ⟨e,ce,p,lp,prime,away,Q,maximal,zero,all⟩ := orbit_bounded_specialization inc.toRingHom
    Subtype.val_injective method (Nat.succ_pos n) d' f' a' fact t' U B (m.totient*E) hU hB radius deg
  have card : Fintype.card (Word d')=m*Fintype.card (Word d) := by
    simp only [Word,Fintype.card_pi,Fintype.card_fin]
    rw [Fin.prod_univ_succ];rfl
  rw [card] at lp
  have head := all 0
  change ∃ z : ℤ,ζ^1-(z:Integers)∈Q at head
  rw [pow_one] at head
  exact ⟨e,ce,p,lp,prime,away,Q,maximal,zero,head,fun i ↦ all i.succ⟩

#print axioms Integers
#print axioms marked_specialization
end
end Erdos478.CyclotomicWitness
