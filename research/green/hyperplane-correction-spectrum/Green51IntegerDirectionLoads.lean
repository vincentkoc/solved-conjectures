import Green51RareCircuitEnergy

/-! # Integer direction counts across a finite set of circuit cosets -/

open scoped Pointwise

open Finset
open scoped Classical
namespace Green51CircuitQuantization

noncomputable def bucket {ι J : Type*} [Fintype J] (f : J → ι) (i : ι) : Finset J :=
  univ.filter fun j => f j=i

theorem collect {ι J : Type*} [Fintype ι] [Fintype J] (f : J → ι) (a : J → ℝ) :
    ∑ i, ∑ j∈bucket f i, a j=∑ j, a j := by
  classical
  simp only [bucket,sum_filter]
  rw [sum_comm]
  simp

theorem loads {ι J : Type*} [Fintype ι] [Fintype J] (f : J → ι) (a : J → ι → ℝ)
    {S L : ℝ} (pos : 0≤S) (nn : ∀ j i, 0≤a j i) (rows : ∀ j i, a j i≤S)
    (columns : ∀ i, ∑ j, a j i≤L) (near : ∀ j, 5*S≤3*∑ i, a j i + 2*a j (f j)) :
    S*∑ i, |(Fintype.card ι:ℝ)*(bucket f i).card-Fintype.card J| ≤
      5*Fintype.card ι*((Fintype.card ι:ℝ)*L-Fintype.card J*S) := by
  classical
  let g : ℝ := Fintype.card ι
  let Q : ℝ := Fintype.card J
  let e j := S-a j (f j)
  let c i := ∑ j∈bucket f i, e j
  let t i : ℝ := (bucket f i).card
  have ge : 0≤g := Nat.cast_nonneg _
  have q0 : 0≤Q := Nat.cast_nonneg _
  have e0 (j:J) : 0≤e j := sub_nonneg.mpr (rows j _)
  have c0 (i:ι) : 0≤c i := sum_nonneg fun j _ => e0 j
  have col : ∑ j, ∑ i, a j i≤g*L := by
    rw [sum_comm]
    simpa [g] using sum_le_sum (s:=univ) (fun i _ => columns i)
  have small : 2*∑ j,e j ≤ 3*(g*L-Q*S) := by
    have each (j:J) : 2*e j+3*S≤3*(∑ i,a j i) := by dsimp [e]; linarith only [near j]
    have take := sum_le_sum (s:=univ) (fun j _ => each j)
    simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul] at take
    change 2*(∑ j,e j)+3*(Q*S)≤3*(∑ j,∑ i,a j i) at take
    linarith only [take,col]
  have slack : 0≤g*L-Q*S := by have := sum_nonneg (s:=univ) (fun j _ => e0 j); linarith
  have room (i:ι) : t i*S ≤ L+c i := by
    have one (j:J) (hj:j∈bucket f i) : S=a j i+e j := by
      dsimp [e];rw [(mem_filter.mp hj).2];ring
    have local' := sum_congr rfl one
    rw [sum_add_distrib] at local'
    have non : ∑ j∈bucket f i, a j i ≤ ∑ j, a j i := sum_le_sum_of_subset_of_nonneg
      (subset_univ _) (fun j _ _ => nn j i)
    have eq : t i*S = (∑ j∈bucket f i,a j i)+c i := by simpa [t,c] using local'
    linarith only [eq,non,columns i]
  have step (i:ι) : S*|g*t i-Q| ≤ 2*(g*c i+(g*L-Q*S))-S*(g*t i-Q) := by
    have bound := mul_le_mul_of_nonneg_left (room i) ge
    have positive := mul_nonneg ge (c0 i)
    rw [show S*|g*t i-Q|=|S*(g*t i-Q)| by rw [abs_mul,abs_of_nonneg pos]]
    apply abs_le.mpr
    constructor <;> nlinarith only [bound,positive,slack]
  have count : ∑ i, t i=Q := by
    simpa [t,Q] using collect f (fun _ => (1:ℝ))
  have sumd : ∑ i, S*(g*t i-Q)=0 := by
    rw [←mul_sum,sum_sub_distrib,←mul_sum,count]
    simp [g]
  have mass : ∑ i, c i=∑ j,e j := collect f e
  have all := sum_le_sum (s:=univ) (fun i _ => step i)
  rw [←mul_sum,sum_sub_distrib,sumd,sub_zero,←mul_sum,sum_add_distrib,←mul_sum,mass] at all
  have scaled := mul_le_mul_of_nonneg_left small ge
  change S*(∑ i, |g*t i-Q|) ≤ 5*g*(g*L-Q*S)
  simp only [sum_const,card_univ,nsmul_eq_mul] at all
  change _ ≤ 2*(g*(∑ j,e j)+g*(g*L-Q*S)) at all
  linarith only [all,scaled]

end Green51CircuitQuantization

#print axioms Green51CircuitQuantization.bucket
#print axioms Green51CircuitQuantization.collect
#print axioms Green51CircuitQuantization.loads
