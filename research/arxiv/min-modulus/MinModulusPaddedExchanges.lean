import MinModulusOrderThreeDifference
/-! A repeated nonzero multiplicity in a cardinality-padded subset exchange contradicts validity. -/
noncomputable section
open Finset
namespace Arxiv.«2607.08366».SubgroupPacking
variable {N : ℕ} [NeZero N]

theorem padded_exchange {A t : Finset (G N)} (v : IsValidMod A) (sub : t⊆A)
    (ha : 0∈A) {x y : G N} (hx : x∈A) (hy : y∈A) {r s : ℕ} (two : 2≤r)
    (budget : r+s≤t.card) (weight : subsetSum t=(r:G N)*x+(s:G N)*y) : False := by
  classical
  let f := fun z : G N => (if z∈A \ t then 1 else 0 : ℕ) +
    (if z=x then r else 0) + (if z=y then s else 0) + (if z=0 then t.card-(r+s) else 0)
  have restrict : A.filter (·∈A \ t)=A \ t := by ext z;simp only [mem_filter];exact and_iff_right_of_imp (fun h => sdiff_subset h)
  have count : ∑ z∈A,f z=A.card := by
    simp only [f,sum_add_distrib,sum_ite_eq',hx,hy,ha,if_true]
    rw [←sum_filter,restrict,sum_const,nsmul_eq_mul,mul_one,card_sdiff_of_subset sub]
    simp only [Nat.cast_id]
    have le := card_le_card sub
    omega
  have expand (z : G N) : (f z:G N)*z = (if z∈A \ t then z else 0)
      + (if z=x then (r:G N)*x else 0) + (if z=y then (s:G N)*y else 0) := by
    have one : ((if z∈A \ t then 1 else 0 : ℕ):G N)*z=(if z∈A \ t then z else 0) := by split_ifs <;> simp
    have point (a : G N) (n : ℕ) : ((if z=a then n else 0 : ℕ):G N)*z=(if z=a then (n:G N)*a else 0) := by
      by_cases e : z=a
      · simp [e]
      · simp [e]
    simp only [f,Nat.cast_add,add_mul,one,point,mul_zero,ite_self,add_zero]
  have weighted : ∑ z∈A,(f z:G N)*z=∑ z∈A,z := by
    simp only [expand,sum_add_distrib,sum_ite_eq',hx,hy,if_true]
    rw [←sum_filter,restrict,add_assoc,←weight]
    exact sum_sdiff sub
  have H := v f count weighted x hx
  simp only [f,ite_true,eq_self] at H
  omega

theorem three_kernel_values {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]
    (φ : G N →+ K) {d : G N} (hd : φ d=0) (order : addOrderOf d=3) (three : kernelSize φ=3)
    {z : G N} (hz : φ z=0) : z=0 ∨ z=d ∨ z=d+d := by
  classical
  have n0 : d≠0 := by rintro rfl;simp at order
  have n2 : d+d≠0 := by
    intro h
    have two : 2 • d=0 := by simpa only [two_nsmul] using h
    have := (addOrderOf_dvd_iff_nsmul_eq_zero.mpr two)
    rw [order] at this
    omega
  let T : Finset (G N) := {0,d,d+d}
  let U := (univ : Finset (G N)).filter (fun t => φ t=0)
  have card : T.card=3 := by simp [T,n0,n0.symm,n2,n2.symm]
  have sub : T⊆U := by
    intro t ht
    simp only [T,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl <;> simp [U,hd]
  have eq : T=U := eq_of_subset_of_card_le sub (by change kernelSize φ≤_;rw [three,card])
  have mem : z∈U := mem_filter.mpr ⟨mem_univ _,hz⟩
  simpa only [←eq,T,mem_insert,mem_singleton] using mem

#print axioms Arxiv.«2607.08366».SubgroupPacking.padded_exchange
#print axioms Arxiv.«2607.08366».SubgroupPacking.three_kernel_values
end Arxiv.«2607.08366».SubgroupPacking
