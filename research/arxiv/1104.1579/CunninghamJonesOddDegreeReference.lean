import CunninghamJonesTameGaloisOrders

/-! The zero-constant finite Jones polynomial has zero and the
nonidentity jth roots of unity as its simple roots. -/
namespace CunninghamChain.JonesFactorCounting.TameFields
open Polynomial Finset
open scoped Classical
noncomputable section

abbrev finiteLocal (m j : ℕ) := (finiteModel m j).map embedTwo

theorem finiteLocal_degree (m : ℕ) {j : ℕ} (jp : 0<j) : (finiteLocal m j).natDegree=j := by
  rw [(finite_monic (m:=m) jp).natDegree_map]
  unfold finiteModel
  rw [((jonesSumPolynomial_shape _ _).2 jp).natDegree_map,(jonesSumPolynomial_shape _ _).1]

theorem geometric_model (m j : ℕ) :
    finiteLocal m j=C (m:ℚ_[2])+X*∑ i∈range j,X^i := by
  unfold finiteLocal finiteModel jonesSumPolynomial
  simp [Polynomial.map_sum,Finset.mul_sum,pow_succ']

theorem zero_reference_separable {j : ℕ} (jp : 0<j) : (finiteLocal 0 j).Separable := by
  have powsep : (X^j-1:LocalPolynomial).Separable := X_pow_sub_one_separable_iff.mpr (Nat.cast_ne_zero.mpr jp.ne')
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero jp.ne'
  have cop : IsCoprime (X:LocalPolynomial) (X^(i+1)-1) := by
    refine ⟨X^i,-1,?_⟩
    rw [pow_succ];ring
  apply (separable_X.mul powsep cop).of_dvd
  refine ⟨X-1,?_⟩
  rw [geometric_model,Nat.cast_zero,C_0,zero_add,mul_assoc,geom_sum_mul]

theorem zero_reference_roots {j : ℕ} (jp : 0<j) (x : Dyadic) :
    x∈(finiteLocal 0 j).rootSet Dyadic ↔ x=0 ∨ (x^j=1 ∧ x≠1) := by
  have mon : (finiteLocal 0 j).Monic := (finite_monic jp).map _
  rw [mon.mem_rootSet,geometric_model]
  simp only [Nat.cast_zero,C_0,zero_add,map_mul,aeval_X,map_sum,map_pow,mul_eq_zero]
  apply or_congr_right
  have prod := geom_sum_mul x j
  constructor
  · intro zero
    refine ⟨by rw [zero,zero_mul] at prod;linear_combination -prod,?_⟩
    rintro rfl
    simp [jp.ne'] at zero
  · rintro ⟨pow,ne⟩
    rw [pow,sub_self,mul_eq_zero] at prod
    exact prod.resolve_right (sub_ne_zero.mpr ne)

theorem zero_reference_apart {j : ℕ} (odd : Odd j) {x y : Dyadic}
    (hx : x∈(finiteLocal 0 j).rootSet Dyadic) (hy : y∈(finiteLocal 0 j).rootSet Dyadic) (ne : x≠y) :
    1≤‖x-y‖ := by
  rcases (zero_reference_roots odd.pos x).mp hx with rfl|⟨px,_⟩
  · rcases (zero_reference_roots odd.pos y).mp hy with rfl|⟨py,_⟩
    · exact (ne rfl).elim
    · simp [root_unit_norm odd.pos py]
  · rcases (zero_reference_roots odd.pos y).mp hy with rfl|⟨py,_⟩
    · simp [root_unit_norm odd.pos px]
    · have yn : y≠0 := by intro z;rw [z,zero_pow odd.pos.ne'] at py;exact zero_ne_one py
      exact (root_unit_norm odd.pos py) ▸ separated odd yn (px.trans py.symm) ne

#print axioms zero_reference_separable
#print axioms zero_reference_roots
#print axioms zero_reference_apart
end
end CunninghamChain.JonesFactorCounting.TameFields
