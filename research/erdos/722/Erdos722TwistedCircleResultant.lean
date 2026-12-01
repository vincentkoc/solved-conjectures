import Erdos722QuadraticChartNorm

/-! A quadratic equation and an equation linear in the second coordinate
have at most as many common affine points as the degree of their nonzero
resultant. Rows on which the linear equation vanishes contribute twice. -/
namespace Erdos722.OvoidSections
open Polynomial Finset
open scoped Polynomial Classical
variable {K : Type*} [Field K]
noncomputable section

def rowResultant (L Q A B : K[X]) := B^2-L*A*B-Q*A^2

theorem resultant_root (L Q A B : K[X]) {x y : K} (first : y^2=L.eval x*y+Q.eval x)
    (second : A.eval x*y=B.eval x) : (rowResultant L Q A B).IsRoot x := by
  change (rowResultant L Q A B).eval x=0
  simp only [rowResultant,eval_sub,eval_mul,eval_pow,←second]
  linear_combination (A.eval x)^2*first

theorem resultant_double (L Q A B : K[X]) {x : K} (hA : A.eval x=0) (hB : B.eval x=0) :
    (X-C x)^2∣rowResultant L Q A B := by
  obtain ⟨a,ra⟩ := dvd_iff_isRoot.mpr (show A.IsRoot x from hA)
  obtain ⟨b,rb⟩ := dvd_iff_isRoot.mpr (show B.IsRoot x from hB)
  refine ⟨rowResultant L Q a b,?_⟩
  rw [ra,rb]
  unfold rowResultant
  ring

theorem quadratic_row {S : Finset (K×K)} {x l q : K} (fst : ∀ z∈S,z.1=x)
    (eq : ∀ z∈S,z.2^2=l*z.2+q) : S.card≤2 := by
  classical
  obtain empty|⟨⟨a,b⟩,hit⟩ := S.eq_empty_or_nonempty
  · simp [empty]
  have hb : b^2=l*b+q := eq _ hit
  apply (card_le_card (t:={(x,b),(x,l-b)}) ?_).trans card_le_two
  rintro ⟨u,v⟩ hv
  have hu : u=x := fst _ hv
  have he : v^2=l*v+q := eq _ hv
  have z : (v-b)*(v+b-l)=0 := by linear_combination he-hb
  rcases mul_eq_zero.mp z with h|h
  · simp [hu,sub_eq_zero.mp h]
  · have hv' : v=l-b := by linear_combination h
    simp [hu,hv']

theorem common_rows [Fintype K] (L Q A B : K[X]) (nz : rowResultant L Q A B≠0)
    (S : Finset (K×K)) (quad : ∀ z∈S,z.2^2=L.eval z.1*z.2+Q.eval z.1)
    (lin : ∀ z∈S,A.eval z.1*z.2=B.eval z.1) : S.card≤(rowResultant L Q A B).natDegree := by
  classical
  let R := rowResultant L Q A B
  have bound (x : K) : (S.filter (fun z ↦ z.1=x)).card≤R.roots.count x := by
    rw [count_roots]
    let T := S.filter fun z ↦ z.1=x
    change T.card≤R.rootMultiplicity x
    obtain empty|⟨z,hz⟩ := T.eq_empty_or_nonempty
    · simp [empty]
    have membership (v : K×K) (hv : v∈T) : v∈S ∧ v.1=x := mem_filter.mp hv
    have zmem := membership z hz
    have qv (v : K×K) (hv : v∈T) : v.2^2=L.eval x*v.2+Q.eval x := by
      simpa only [(membership v hv).2] using quad v (membership v hv).1
    have av (v : K×K) (hv : v∈T) : A.eval x*v.2=B.eval x := by
      simpa only [(membership v hv).2] using lin v (membership v hv).1
    by_cases ha : A.eval x=0
    · have hb : B.eval x=0 := by rw [←av z hz,ha,zero_mul]
      exact (quadratic_row (fun v hv ↦ (membership v hv).2) qv).trans
        ((le_rootMultiplicity_iff nz).mpr (resultant_double L Q A B ha hb))
    · have one : T.card≤1 := card_le_one.mpr (fun u hu v hv ↦ Prod.ext
          ((membership u hu).2.trans (membership v hv).2.symm)
          (mul_left_cancel₀ ha ((av u hu).trans (av v hv).symm)))
      apply one.trans
      apply (le_rootMultiplicity_iff nz).mpr
      rw [pow_one]
      exact dvd_iff_isRoot.mpr (resultant_root L Q A B (qv z hz) (av z hz))
  calc
    S.card = ∑ x : K,(S.filter fun z ↦ z.1=x).card :=
      card_eq_sum_card_fiberwise (f:=Prod.fst) (fun _ _ ↦ mem_univ _)
    _ ≤ ∑ x : K,R.roots.count x := sum_le_sum (fun x _ ↦ bound x)
    _ = R.roots.card := Multiset.sum_count_eq_card (fun _ _ ↦ mem_univ _)
    _ ≤ R.natDegree := R.card_roots'

#print axioms rowResultant
#print axioms resultant_root
#print axioms resultant_double
#print axioms quadratic_row
#print axioms common_rows
end
end Erdos722.OvoidSections
