import Erdos722OrdinaryCircleIntersections

/-! A full classical circle is closed under exchanging the two roots in
each vertical column. If it were also a Suzuki–Tits circle, its first
coordinates would all solve one monic equation of small degree. -/
namespace Erdos722.OvoidSections
open Finset Polynomial
open scoped Polynomial Classical
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

theorem common_circle_columns (t : ℕ) (large : 2<2^t) {B : Finset (Label K)}
    (bc : circle classicalNorm B) (tc : circle (titsNorm (iterateFrobenius K 2 t)) B)
    (finiteB : none∉B) : B.card≤2*2^t := by
  classical
  obtain ⟨a,b,c,first⟩ := quadratic_equation bc finiteB
  obtain ⟨u,v,w,second⟩ := twisted_equation t tc finiteB
  let P : K[X] := (X+C b)^(2^t)-(X+C v)*(X+C b)
  have left : ((X+C b)^(2^t)).natDegree=2^t := by simp [natDegree_pow]
  have low : ((X+C v)*(X+C b)).natDegree≤2 := natDegree_mul_le.trans (by simp)
  have deg : P.natDegree=2^t := (natDegree_sub_eq_left_of_natDegree_lt (by omega)).trans left
  have nz : P≠0 := by intro h;rw [h,natDegree_zero] at deg;omega
  let S := B.eraseNone
  have roots (z : K×K) (hit : z∈S) : z.1∈P.roots.toFinset := by
    rcases z with ⟨x,y⟩
    have hy := mem_eraseNone.mp hit
    let l := x+b
    have f := (first x y).mp hy
    have tw := (second x y).mp hy
    have fy : (y+l)^2=(x+b)*(y+l)+(x^2+(a*x+c)) := by
      rw [add_sq,(CharTwo.two_eq_zero : (2:K)=0),zero_mul,zero_mul,add_zero,f]
      dsimp [l]
      ring
    have other := (second x (y+l)).mp ((first x (y+l)).mpr fy)
    have add : (y+l)^(2^t)=y^(2^t)+l^(2^t) := (iterateFrobenius K 2 t).map_add y l
    rw [add] at other
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots nz).mpr
    change P.eval x=0
    simp only [P,eval_sub,eval_pow,eval_add,eval_X,eval_C,eval_mul]
    dsimp [l] at other
    linear_combination other-tw
  rw [←card_eraseNone_of_not_mem finiteB]
  change S.card≤2*2^t
  calc
    S.card = ∑ x∈P.roots.toFinset,(S.filter fun z ↦ z.1=x).card :=
      card_eq_sum_card_fiberwise (f:=Prod.fst) (fun z hz ↦ roots z hz)
    _ ≤ ∑ _x∈P.roots.toFinset,2 := sum_le_sum (fun x _ ↦
      quadratic_row (fun z h ↦ (mem_filter.mp h).2) (fun z h ↦ by
        obtain ⟨hit,fst⟩ := mem_filter.mp h
        simpa only [fst] using (first z.1 z.2).mp (mem_eraseNone.mp hit)))
    _ ≤ 2*2^t := by
      simp only [sum_const,nsmul_eq_mul]
      rw [mul_comm]
      exact Nat.mul_le_mul_left _ (P.roots.toFinset_card_le.trans (P.card_roots'.trans deg.le))

theorem equality_forces_infinity (m : ℕ) (hm : 0 < m) (ord : Fintype.card K=2^(2*m+1))
    {B : Finset (Label K)} (bc : circle classicalNorm B)
    (tc : circle (titsNorm (iterateFrobenius K 2 (m+1))) B) : none∈B := by
  by_contra h
  have a : (2:ℕ)^2≤2^(m+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have lim := common_circle_columns (m+1) (by omega) bc tc h
  have size := bc.1
  rw [ord] at size
  have pow : 2*2^(m+1)≤2^(2*m+1) := by
    rw [mul_comm,←pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem common_circle_iff (m : ℕ) (hm : 0 < m) (ord : Fintype.card K=2^(2*m+1))
    (B : Finset (Label K)) :
    B∈design classicalNorm ∧ B∈design (titsNorm (iterateFrobenius K 2 (m+1))) ↔
    B∈design classicalNorm ∧ none∈B := by
  classical
  simp only [design,mem_filter,mem_univ,true_and]
  exact and_congr_right (fun bc ↦ ⟨equality_forces_infinity m hm ord bc,
    fun inf ↦ (identical_at_infinity _ _ inf).mp bc⟩)

#print axioms common_circle_columns
#print axioms equality_forces_infinity
#print axioms common_circle_iff
end Erdos722.OvoidSections
