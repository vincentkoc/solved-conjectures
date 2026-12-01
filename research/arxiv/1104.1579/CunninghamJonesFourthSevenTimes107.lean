import CunninghamJonesCyclicDegreeSplit
import CunninghamJonesFourthCyclicWitness

/-! At degree 7 times 107 the reductions at 3 and 19 leave incompatible
degree residues modulo 53. -/
namespace CunninghamChain.CyclicJones
open Polynomial
open scoped Polynomial

private theorem seven_order {p : ℕ} (which : p=3 ∨ p=19) : orderOf (p:ZMod 7)=6 := by
  apply (orderOf_eq_iff (by decide : 0<6)).mpr
  constructor
  · rcases which with rfl|rfl <;> decide
  · intro m hm mp
    interval_cases m <;> rcases which with rfl|rfl <;> decide

set_option maxRecDepth 8000 in
private theorem large_orders {p : ℕ} (which : p=3 ∨ p=19) :
    53∣orderOf (p:ZMod 107) ∧ 53∣orderOf (p:ZMod 749) := by
  constructor
  · apply order_prime_factor (e:=1) _ (by decide : Nat.Prime 53) <;>
      rcases which with rfl|rfl <;> decide
  · apply order_prime_factor (e:=6) _ (by decide : Nat.Prime 53) <;>
      rcases which with rfl|rfl <;> decide

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1800000 in
private theorem degrees_749 {p : ℕ} [Fact p.Prime] (which : p=3 ∨ p=19) {F : (ZMod p)[X]}
    (dv : F∣∑ i ∈ Finset.range 749, (X:(ZMod p)[X])^i) : F.natDegree%53=0 ∨ F.natDegree%53=6 := by
  let C (d : ℕ) := cyclotomic d (ZMod p)
  have prod : F∣C 7*(C 107*C 749) := by
    rw [← prod_cyclotomic_eq_geom_sum (by decide : 0<749)] at dv
    rw [show (749:ℕ).divisors.erase 1={7,107,749} by decide] at dv
    simpa [C,mul_assoc] using dv
  obtain ⟨f,g,df,dg,fg⟩ := exists_dvd_and_dvd_of_dvd_mul prod
  obtain ⟨u,v,du,dv,uv⟩ := exists_dvd_and_dvd_of_dvd_mul dg
  have cop (d : ℕ) (h₃ : Nat.Coprime 3 d) (h₁₉ : Nat.Coprime 19 d) : p.Coprime d :=
    which.elim (fun eq => eq ▸ h₃) (fun eq => eq ▸ h₁₉)
  have d₁ := cyclotomic_divisor_degree (cop 7 (by decide) (by decide)) df
  have d₂ := (large_orders which).1.trans (cyclotomic_divisor_degree (cop 107 (by decide) (by decide)) du)
  have d₃ := (large_orders which).2.trans (cyclotomic_divisor_degree (cop 749 (by decide) (by decide)) dv)
  rw [seven_order which] at d₁
  have cap := natDegree_le_of_dvd df (cyclotomic_ne_zero 7 (ZMod p))
  rw [show (C 7).natDegree=(7:ℕ).totient from natDegree_cyclotomic ..] at cap
  have t : (7:ℕ).totient=6 := by decide
  rw [t] at cap
  have nf := ne_zero_of_dvd_ne_zero (cyclotomic_ne_zero 7 (ZMod p)) df
  have nu := ne_zero_of_dvd_ne_zero (cyclotomic_ne_zero 107 (ZMod p)) du
  have nv := ne_zero_of_dvd_ne_zero (cyclotomic_ne_zero 749 (ZMod p)) dv
  rw [fg,uv,natDegree_mul nf (mul_ne_zero nu nv),natDegree_mul nu nv]
  have zero := Nat.mod_eq_zero_of_dvd (dvd_add d₂ d₃)
  have choices : f.natDegree=0 ∨ f.natDegree=6 := by omega
  rcases choices with h|h <;> rw [h,Nat.add_mod,zero] <;> norm_num

theorem degree_749 : Irreducible ((jonesSumPolynomial 342 749).map (Int.castRingHom ℚ)) := by
  by_contra red
  obtain ⟨A,B,ha,hb,prod,a₀,b₀⟩ := fourth_split (by decide : 0<749) (by decide) red
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  have ar := degrees_749 (Or.inr rfl : 19=3 ∨ 19=19)
    (complement_dvd_repunit (by decide : 19∣342) prod (by rw [b₀];decide))
  have br := degrees_749 (Or.inl rfl : 3=3 ∨ 3=19)
    (complement_dvd_repunit (by decide : 3∣342) (mul_comm A B ▸ prod) (by rw [a₀];decide))
  rw [ha.natDegree_map] at ar
  rw [hb.natDegree_map] at br
  have total : A.natDegree+B.natDegree=749 := by rw [←ha.natDegree_mul hb,prod,(jonesSumPolynomial_shape 342 749).1]
  omega

#print axioms degree_749
end CunninghamChain.CyclicJones
