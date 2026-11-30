import Mathlib

/-! # The short root-sum interval on a circle -/

namespace Green60CircleRootSums

open Finset

def pairs (A : Finset ℕ) (s : ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ A).filter fun z => z.1≤z.2 ∧ z.1^2+z.2^2=s

def rootSum (z : ℕ × ℕ) : ℕ := z.1+z.2

theorem pair_mem {A : Finset ℕ} {s : ℕ} {z : ℕ × ℕ} :
    z∈pairs A s ↔ z.1∈A ∧ z.2∈A ∧ z.1≤z.2 ∧ z.1^2+z.2^2=s := by
  simp [pairs,and_assoc]

theorem recovered {a b c d : ℕ} (h : a+b=c+d) (e : a^2+b^2=c^2+d^2) (ab : a≤b) (cd : c≤d) :
    a=c ∧ b=d := by
  have : (a:ℤ)+(b:ℤ)=c+d := by exact_mod_cast h
  have e' : (a:ℤ)^2+(b:ℤ)^2=c^2+d^2 := by exact_mod_cast e
  have prod : ((a:ℤ)-c)*(a-d)=0 := by
    have h2 : 2*(((a:ℤ)-c)*(a-d))=0 := by linear_combination ((a:ℤ)-b-c-d)*this+e'
    omega
  rcases mul_eq_zero.mp prod with ha|ha <;> omega

theorem injective {A : Finset ℕ} {s : ℕ} : Set.InjOn rootSum (pairs A s : Set (ℕ × ℕ)) := by
  intro x hx y hy h
  obtain ⟨_,_,a,b⟩ := pair_mem.mp hx
  obtain ⟨_,_,c,d⟩ := pair_mem.mp hy
  obtain ⟨l,r⟩ := recovered h (b.trans d.symm) a c
  exact Prod.ext l r

theorem width {A : Finset ℕ} {s N h : ℕ} (inside : A⊆Icc N (N+h))
    {u v : ℕ × ℕ} (hu : u∈pairs A s) (hv : v∈pairs A s) (le : rootSum u≤rootSum v) :
    4*N*(rootSum v-rootSum u)≤h^2 := by
  obtain ⟨ua,ub,uo,ue⟩ := pair_mem.mp hu
  obtain ⟨va,vb,vo,ve⟩ := pair_mem.mp hv
  obtain ⟨ul,ur⟩ := mem_Icc.mp (inside ua)
  obtain ⟨vl,vr⟩ := mem_Icc.mp (inside va)
  have ubnd := mem_Icc.mp (inside ub)
  have vbnd := mem_Icc.mp (inside vb)
  unfold rootSum at *
  zify [le]
  zify at le ue ve uo vo ul ur vl vr
  obtain ⟨ubl,ubr⟩ := ubnd
  obtain ⟨vbl,vbr⟩ := vbnd
  zify at ubl ubr vbl vbr
  have dha : (u.2:ℤ)-u.1≤h := by omega
  have small : ((u.2:ℤ)-u.1)^2 ≤ (h:ℤ)^2 := by
    nlinarith [mul_nonneg (show (0:ℤ)≤h+(u.2-u.1:ℤ) by omega) (sub_nonneg.mpr dha)]
  nlinarith [mul_nonneg (show (0:ℤ)≤(u.1:ℤ)+u.2+v.1+v.2-4*N by omega)
    (show (0:ℤ)≤(v.1:ℤ)+v.2-u.1-u.2 by omega), sq_nonneg ((v.2:ℤ)-v.1)]

end Green60CircleRootSums

#print axioms Green60CircleRootSums.width
