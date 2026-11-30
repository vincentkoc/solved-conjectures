import CunninghamJonesAuxiliaryEvaluation
import CunninghamJonesDiscriminantAnnulus

/-! Degree and constant term of the even Jones factor on either side of the prescribed degree. -/
namespace CunninghamChain.JonesDiscriminant
open Polynomial Finset JonesDyadic
open scoped Polynomial

private theorem constant_product {A : ℤ[X]} (ha : A.Monic) {d : ℕ} {z : Fin d → ℂ}
    (roots : (A.map (Int.castRingHom ℂ)).roots=univ.val.map z) :
    ∏ i, ‖z i‖ = ((A.coeff 0).natAbs:ℝ) := by
  have ev := product_evaluation (ha.map (Int.castRingHom ℂ)) roots 0
  have val : (A.map (Int.castRingHom ℂ)).eval 0=((A.coeff 0:ℤ):ℂ) := by
    simp only [←Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_map,Int.coe_castRingHom]
  rw [val] at ev
  have h := congrArg norm ev
  simpa [norm_prod,Complex.norm_intCast] using h.symm

private theorem off_diagonal_value {t j : ℕ} (ht : 0<t) (ho : Odd t) (hne : j≠t)
    {A : ℤ[X]} (hA : EvenIrreducible t j A) : 2^(min t j+1)≤(A.eval (-2)).natAbs := by
  obtain ⟨_,_,dv,he⟩ := hA
  have nz : A.eval (-2)≠0 := by
    obtain ⟨B,hB⟩ := dv
    intro hz
    apply evaluation_ne_zero ho hne
    rw [hB,eval_mul,hz,zero_mul]
  have h := factor_evaluation_dvd ht ho dv he
  simpa only [Int.natAbs_pow,show (2:ℤ).natAbs=2 by rfl] using
    Nat.le_of_dvd (Int.natAbs_pos.mpr nz) (Int.natAbs_dvd_natAbs.mpr h)

private theorem factor_roots {t j : ℕ} (ht : 3≤t) (ho : Odd t)
    {A : ℤ[X]} (hA : EvenIrreducible t j A) :
    ∃ z : Fin A.natDegree → ℂ, Function.Injective z ∧
      (A.map (Int.castRingHom ℂ)).roots = univ.val.map z ∧ ∀ i, 1≤‖z i‖ := by
  classical
  let d := A.natDegree
  let f := Int.castRingHom ℂ
  let G := A.map f
  obtain ⟨ha,ia,dv,he⟩ := hA
  have dg : G.natDegree=d := ha.natDegree_map _
  have enum : ∃ z : Fin d → ℂ,Function.Injective z ∧ G.roots=univ.val.map z := by
    rw [←dg]
    exact enumerate_roots (simple_complex_factor ha ia)
  obtain ⟨z,zi,zr⟩ := enum
  have lo (i : Fin d) : 1≤‖z i‖ := by
    have mem : z i∈G.roots := by rw [zr];exact Multiset.mem_map.mpr ⟨i,by simp,rfl⟩
    exact (annulus ht ho ((isRoot_of_mem_roots mem).dvd (Polynomial.map_dvd f dv))).1.le
  exact ⟨z,zi,zr,lo⟩

theorem dyadic_value_upper {t j : ℕ} (ht : 3≤t) (ho : Odd t)
    {A : ℤ[X]} (hA : EvenIrreducible t j A) :
    (A.eval (-2)).natAbs ≤ 3^A.natDegree*(A.coeff 0).natAbs := by
  classical
  obtain ⟨z,_,zr,lo⟩ := factor_roots ht ho hA
  have ev := product_evaluation (hA.1.map (Int.castRingHom ℂ)) zr (-2:ℂ)
  have val : (A.map (Int.castRingHom ℂ)).eval (-2)=((A.eval (-2):ℤ):ℂ) := by
    simpa only [map_neg,map_ofNat,Int.coe_castRingHom] using
      (eval_map_apply (p:=A) (f:=Int.castRingHom ℂ) (-2:ℤ))
  rw [val] at ev
  have h : ((A.eval (-2)).natAbs:ℝ) ≤ 3^A.natDegree*((A.coeff 0).natAbs:ℝ) := by
    calc
      _ = ∏ i, ‖(-2:ℂ)-z i‖ := by rw [←norm_prod,←ev,Complex.norm_intCast];simp
      _ ≤ ∏ i, 3*‖z i‖ := by
        apply prod_le_prod (fun _ _ => norm_nonneg _)
        intro i _
        have tri := norm_sub_le (-2:ℂ) (z i)
        norm_num at tri
        linarith [lo i]
      _ = _ := by rw [prod_mul_distrib,constant_product hA.1 zr];simp
  exact_mod_cast h

theorem constant_bit_constraint {t j e : ℕ} (ht : 3≤t) (ho : Odd t) (hne : j≠t)
    {A : ℤ[X]} (hA : EvenIrreducible t j A) (cap : (A.coeff 0).natAbs≤2^e) :
    min t j+1 ≤ 2*A.natDegree+e := by
  have h := (off_diagonal_value (by omega : 0<t) ho hne hA).trans (dyadic_value_upper ht ho hA)
  have b := h.trans (Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 3≤2^2) _) cap)
  rw [←pow_mul,←pow_add] at b
  exact (pow_le_pow_iff_right₀ (by decide : 1<(2:ℕ))).mp b

/-- Each choice of k gives a tradeoff between the degree and the size of the constant term. -/
theorem factor_constant_certificate {t j : ℕ} (ht : 3≤t) (ho : Odd t) (hne : j≠t)
    {A : ℤ[X]} (hA : EvenIrreducible t j A) {k : ℕ} (hk : 0<k) :
    k*(min t j+1) ≤ k*A.natDegree+A.natDegree+2*k^2+
      (A.natDegree+k)*(Nat.log 2 (A.natDegree+k)+Nat.log 2 (A.coeff 0).natAbs+2) := by
  classical
  let d := A.natDegree
  let u := (A.coeff 0).natAbs
  let N := d+k
  obtain ⟨ha,ia,dv,he⟩ := hA
  obtain ⟨z,zi,zr,lo⟩ := factor_roots ht ho ⟨ha,ia,dv,he⟩
  have b := auxiliary_row_evaluation ha hk zi zr lo lo (fun _ => le_rfl)
  rw [constant_product ha zr] at b
  have bn : (A.eval (-2)).natAbs^k ≤ 2^((k+1)*d)*4^(k*k)*N.factorial*u^N := by
    exact_mod_cast b
  have powN := (Nat.lt_pow_succ_log_self (by decide : 1<2) N).le
  have powU := (Nat.lt_pow_succ_log_self (by decide : 1<2) u).le
  have fl : N.factorial ≤ (2^(Nat.log 2 N+1))^N := N.factorial_le_pow.trans (Nat.pow_le_pow_left powN _)
  have hl := off_diagonal_value (by omega : 0<t) ho hne ⟨ha,ia,dv,he⟩
  have cb : 2^((min t j+1)*k) ≤
      2^((k+1)*d+2*(k*k)+(Nat.log 2 N+1)*N+(Nat.log 2 u+1)*N) := by
    calc
      _ = (2^(min t j+1))^k := pow_mul ..
      _ ≤ _ := (Nat.pow_le_pow_left hl k).trans bn
      _ ≤ 2^((k+1)*d)*4^(k*k)*(2^(Nat.log 2 N+1))^N*(2^(Nat.log 2 u+1))^N :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ fl) (Nat.pow_le_pow_left powU _)
      _ = _ := by simp only [pow_add,pow_mul];rfl
  have cl := (pow_le_pow_iff_right₀ (by decide : 1<(2:ℕ))).mp cb
  change k*(min t j+1)≤k*d+d+2*k^2+N*(Nat.log 2 N+Nat.log 2 u+2)
  nlinarith only [cl]

#print axioms dyadic_value_upper
#print axioms constant_bit_constraint
#print axioms factor_constant_certificate
end CunninghamChain.JonesDiscriminant
