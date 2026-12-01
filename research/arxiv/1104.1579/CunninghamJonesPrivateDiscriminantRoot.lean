import CunninghamJonesExtremalBranch

/-! The smallest shift has a simple discriminant zero independent of all the larger shifts. -/
namespace CunninghamChain.JonesDiscriminantRank
open Polynomial Finset JonesJointFields
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

def criticalSet (p : K[X]) := p.derivative.roots.toFinset
def branchLine (p : K[X]) (b s : K) (i : ℕ × K) : K[X] :=
  C (p.eval i.2-b)-C (4^i.1*s)*X
def branchProduct (p : K[X]) (b s : K) (A : Finset ℕ) : K[X] :=
  ∏ i ∈ A ×ˢ criticalSet p,branchLine p b s i

theorem private_line [IsAlgClosed K] {p : K[X]} {A : Finset ℕ} {b s : K}
    (ne : A.Nonempty) (hd : 1<p.natDegree) (ns : s≠0) (reg : (p-C b).Separable)
    (dist : ∀ c d, p.derivative.eval c=0 → p.derivative.eval d=0 → p.eval c=p.eval d → c=d) :
    ∃ i ∈ A ×ˢ criticalSet p, ∃ u, (branchLine p b s i).eval u=0 ∧
      ∀ j ∈ A ×ˢ criticalSet p,j≠i → (branchLine p b s j).eval u≠0 := by
  obtain ⟨c,hc,away⟩ := extremal_critical hd reg
  have pd : 0 < p.derivative.natDegree := by rw [natDegree_derivative];omega
  have nz := ne_zero_of_natDegree_gt pd
  have crit (y : K) : y ∈ criticalSet p ↔ p.derivative.eval y=0 := by
    simp [criticalSet,mem_roots nz,IsRoot]
  let k := A.min' ne
  let u := (p.eval c-b)/(4^k*s)
  have non (i : ℕ) : (4:K)^i*s≠0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) ns
  have val : (4:K)^k*s*u=p.eval c-b := by dsimp [u];field_simp
  have ev (i : ℕ × K) : (branchLine p b s i).eval u=p.eval i.2-b-4^i.1*s*u := by simp [branchLine]
  refine ⟨(k,c),mem_product.mpr ⟨A.min'_mem ne,(crit c).mpr hc⟩,u,by rw [ev];dsimp only;rw [val,sub_self],?_⟩
  rintro ⟨j,d⟩ hj diff zero
  obtain ⟨jmem,dmem⟩ := mem_product.mp hj
  have dcrit := (crit d).mp dmem
  have eq : p.eval d-b=(4:K)^j*s*u := sub_eq_zero.mp (by simpa only [ev] using zero)
  have le : k≤j := A.min'_le _ jmem
  by_cases same : j=k
  · subst j
    have z : d=c := dist _ _ dcrit hc (by rw [val] at eq;linear_combination eq)
    exact diff (Prod.ext rfl z)
  · apply away (j-k) (by omega) d dcrit
    rw [eq,←val,←mul_assoc,←mul_assoc,←pow_add,Nat.sub_add_cancel le]

theorem private_zero [IsAlgClosed K] {p : K[X]} {A : Finset ℕ} {b s : K}
    (ne : A.Nonempty) (hd : 1<p.natDegree) (ns : s≠0) (reg : (p-C b).Separable)
    (dist : ∀ c d, p.derivative.eval c=0 → p.derivative.eval d=0 → p.eval c=p.eval d → c=d) :
    ∃ u, (branchProduct p b s A).eval u=0 ∧ (branchProduct p b s A).derivative.eval u≠0 := by
  obtain ⟨i,hi,u,zero,other⟩ := private_line ne hd ns reg dist
  let J := A ×ˢ criticalSet p
  let g := ∏ j ∈ J.erase i,branchLine p b s j
  have ge : g.eval u≠0 := by
    rw [show g=∏ j ∈ J.erase i,branchLine p b s j from rfl,eval_prod]
    exact prod_ne_zero_iff.mpr (fun j h => other j (mem_of_mem_erase h) (ne_of_mem_erase h))
  have fact : branchProduct p b s A=branchLine p b s i*g := (mul_prod_erase J _ hi).symm
  have der : (branchLine p b s i).derivative.eval u= -(4^i.1*s) := by
    simp only [branchLine,derivative_sub,derivative_C,derivative_mul,derivative_X,zero_mul,
      mul_one,zero_add,zero_sub,eval_neg,eval_C]
  refine ⟨u,by rw [fact,eval_mul,zero,zero_mul],?_⟩
  rw [fact,derivative_mul,eval_add,eval_mul,eval_mul,zero,zero_mul,add_zero,der]
  exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (by norm_num)) ns)) ge

#print axioms private_zero
end
end CunninghamChain.JonesDiscriminantRank
