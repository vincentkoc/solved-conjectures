import FormalConjectures.ErdosProblems.«34»

/-! The ordinary multiplication table has a finite weighted second-moment
bound for every periodic positive weight. A represented product is counted
once on the output side and at least once on the pair side. -/

open Finset

namespace Erdos34WeightedProductValues

def table (N : ℕ) : Finset ℕ := (range N ×ˢ range N).image (fun t => t.1*t.2)

theorem weighted (N : ℕ) (w : ℕ → ℝ) (hw : ∀ z,0<w z) :
    ((table N).card:ℝ)^2 ≤
      (∑ z∈range (N*N),w z)*(∑ x∈range N,∑ y∈range N,(w (x*y))⁻¹) := by
  let T := table N
  have sub : T⊆range (N*N) := by
    intro z hz
    obtain ⟨⟨x,y⟩,ht,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp ht
    exact mem_range.mpr (Nat.mul_lt_mul_of_lt_of_lt (mem_range.mp hx) (mem_range.mp hy))
  have out := sum_le_sum_of_subset_of_nonneg sub (f:=w) (fun z _ _ => (hw z).le)
  have dom : ∑ z∈T,(w z)⁻¹ ≤ ∑ x∈range N,∑ y∈range N,(w (x*y))⁻¹ := by
    simpa only [T,table,sum_product] using
      (sum_image_le_of_nonneg (s:=range N ×ˢ range N) (g:=fun t => t.1*t.2)
        (f:=fun z => (w z)⁻¹) (fun z _ => inv_nonneg.mpr (hw z).le))
  have cs := sum_sq_le_sum_mul_sum_of_sq_le_mul T (f:=w) (g:=fun z => (w z)⁻¹)
    (r:=fun _ => (1:ℝ)) (fun z _ => (hw z).le) (fun z _ => inv_nonneg.mpr (hw z).le)
    (fun z _ => by simp [mul_inv_cancel₀ (hw z).ne'])
  simp only [sum_const,nsmul_eq_mul,mul_one] at cs
  exact cs.trans (mul_le_mul out dom (sum_nonneg (fun z _ => inv_nonneg.mpr (hw z).le))
    (sum_nonneg (fun z _ => (hw z).le)))

theorem period_one (q : ℕ) [NeZero q] (f : ZMod q → ℝ) :
    ∑ x∈range q,f x = ∑ x,f x := by
  rw [←Fin.sum_univ_eq_sum_range (fun i : ℕ => f i) q,←Equiv.sum_comp (ZMod.finEquiv q).toEquiv f]
  apply sum_congr rfl
  intro i _
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ q => exact congrArg f (ZMod.natCast_zmod_val (n:=q+1) i)

theorem periods (q b : ℕ) [NeZero q] (f : ZMod q → ℝ) :
    ∑ x∈range (b*q),f x = (b:ℝ)*∑ x,f x := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.succ_mul,sum_range_add,ih]
    simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,zero_add]
    rw [period_one]
    push_cast
    ring

noncomputable def capacity {G : Type*} [Fintype G] [Mul G] (w : G → ℝ) : ℝ :=
  (∑ z,w z)*(∑ x,∑ y,(w (x*y))⁻¹)

theorem block_bound {q : ℕ} [NeZero q] (w : ZMod q → ℝ) (hw : ∀ z,0<w z) (b : ℕ) :
    ((table (b*q)).card:ℝ)^2 ≤ (b:ℝ)^4*q*capacity w := by
  have h := weighted (b*q) (fun z => w z) (fun z => hw z)
  have first : ∑ z∈range (b*q*(b*q)),w z = (b*b*q:ℕ)*∑ z,w z := by
    rw [show b*q*(b*q)=b*b*q*q by ring,periods]
  have sec (i : ZMod q) : ∑ y∈range (b*q),(w (i*y))⁻¹=(b:ℝ)*∑ y,(w (i*y))⁻¹ :=
    periods q b (fun y => (w (i*y))⁻¹)
  simp only [Nat.cast_mul,sec] at h
  rw [first,←mul_sum,periods q b (fun i => ∑ y,(w (i*y))⁻¹)] at h
  push_cast at h
  unfold capacity
  convert h using 1; ring

end Erdos34WeightedProductValues
