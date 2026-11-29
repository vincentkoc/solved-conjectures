import CunninghamJonesDyadicEvaluation

/-! Existence and uniqueness of the monic irreducible factor where the
dyadic evaluation is concentrated. All polynomial divisibility is over ℤ. -/
namespace CunninghamChain.JonesDyadic
open Polynomial
open scoped Polynomial

private theorem exists_even_irreducible {P : ℤ[X]} (hp : P.Monic) (he : 2∣P.coeff 0) :
    ∃ A : ℤ[X], A.Monic ∧ Irreducible A ∧ A∣P ∧ 2∣A.coeff 0 := by
  classical
  let Q (d : ℕ) := ∃ A : ℤ[X], A.Monic ∧ A∣P ∧ 2∣A.coeff 0 ∧ A.natDegree=d
  have nonempty : ∃ d,Q d := ⟨_,P,hp,dvd_rfl,he,rfl⟩
  obtain ⟨A,ha,dv,evenA,da⟩ := Nat.find_spec nonempty
  refine ⟨A,ha,ha.irreducible_iff_natDegree.mpr ⟨?_,?_⟩,dv,evenA⟩
  · rintro rfl
    norm_num at evenA
  · intro B C hb hc hbc
    by_contra! hdeg
    have add := congrArg natDegree hbc
    rw [hb.natDegree_mul hc] at add
    have par : (2:ℤ)∣B.coeff 0*C.coeff 0 := by rwa [←mul_coeff_zero,hbc]
    rcases (Int.prime_two.dvd_mul).mp par with l | r
    · have db : B∣P := dvd_trans (hbc ▸ dvd_mul_right ..) dv
      have := Nat.find_min' nonempty (show Q B.natDegree from ⟨B,hb,db,l,rfl⟩)
      omega
    · have dc : C∣P := dvd_trans (hbc ▸ dvd_mul_left ..) dv
      have := Nat.find_min' nonempty (show Q C.natDegree from ⟨C,hc,dc,r,rfl⟩)
      omega

def EvenIrreducible (t j : ℕ) (A : ℤ[X]) : Prop :=
  A.Monic ∧ Irreducible A ∧ A∣jonesSumPolynomial (jonesConstant t) j ∧ 2∣A.coeff 0

theorem unique_even_irreducible {t j : ℕ} (ht : 0<t) (ho : Odd t) (hj : 0<j) :
    ∃! A, EvenIrreducible t j A := by
  let P := jonesSumPolynomial (jonesConstant t) j
  have c : P.coeff 0 = (jonesConstant t:ℤ) := by
    simp [P,jonesSumPolynomial,finsetSum_coeff,coeff_X_pow]
  have evenP : 2∣P.coeff 0 := by rw [c];have := constant_residue ht ho;omega
  obtain ⟨A,ha,ia,dv,he⟩ := exists_even_irreducible
    ((jonesSumPolynomial_shape _ _).2 hj) evenP
  refine ⟨A,⟨ha,ia,dv,he⟩,?_⟩
  rintro B ⟨hb,ib,db,eb⟩
  obtain ⟨C,hc⟩ := dv
  rw [hc] at db
  rcases ib.prime.dvd_mul.mp db with l | r
  · exact eq_of_monic_of_associated hb ha (ib.associated_of_dvd ia l)
  · obtain ⟨D,hd⟩ := r
    exact (odd_cofactor ht ho hc he (by rw [hd,mul_coeff_zero];exact dvd_mul_of_dvd_left eb _)).elim

theorem macroscopic_factor {t j : ℕ} (ht : 3≤t) (ho : Odd t) (hj : t<j) :
    ∃! A, EvenIrreducible t j A ∧ Irreducible (A.map (Int.castRingHom ℚ)) ∧
      t+1 < 2*A.natDegree := by
  obtain ⟨A,hA,uniq⟩ := unique_even_irreducible (by omega : 0<t) ho (by omega : 0<j)
  obtain ⟨ha,ia,dv,he⟩ := hA
  have ad : 0<A.natDegree := Nat.pos_of_ne_zero fun h => ia.not_isUnit ((ha.natDegree_eq_zero.mp h) ▸ isUnit_one)
  have b := even_factor_degree (k:=1) ht ho (by omega : j≠t) (by simpa using hj) ha ad dv he
  rw [min_eq_left hj.le] at b
  exact ⟨A,⟨⟨ha,ia,dv,he⟩,(IsPrimitive.Int.irreducible_iff_irreducible_map_cast ha.isPrimitive).mp ia,b⟩,
    fun _ h => uniq _ h.1⟩

theorem diagonal_factor {t : ℕ} (ht : 3≤t) (ho : Odd t) {A : ℤ[X]} :
    EvenIrreducible t t A ↔ A=X-C (-2) := by
  let L : ℤ[X] := X-C (-2)
  have dl : L∣jonesSumPolynomial (jonesConstant t) t := by
    apply dvd_iff_isRoot.mpr
    change (jonesSumPolynomial (jonesConstant t) t).eval (-2)=0
    have e := signed_evaluation ho t
    have eve : Even (t+1) := by simpa using ho.add_one
    rw [eve.neg_pow,sub_self] at e
    omega
  have hh : EvenIrreducible t t L := ⟨monic_X_sub_C _,irreducible_X_sub_C _,dl,by
    simp [L,coeff_X_zero]⟩
  obtain ⟨D,hD,uniq⟩ := unique_even_irreducible (by omega : 0<t) ho (by omega : 0<t)
  exact ⟨fun h => (uniq A h).trans (uniq L hh).symm,fun h => h ▸ hh⟩

#print axioms unique_even_irreducible
#print axioms macroscopic_factor
#print axioms diagonal_factor
end CunninghamChain.JonesDyadic
