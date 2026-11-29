import Green33GrowingCyclicBudgets
import Green33LeeLatticeCover

/-! Dimension windows for radius-two Lee lattice covers at an odd divisor of their index. -/
namespace Green33UniformSizeWindows
open Finset Green33AbelianDefect
open scoped Pointwise Classical

private theorem double_scale (b V:ℕ) :
    intervalScale (2*b) (2*V)≤2*intervalScale b V := by
  unfold intervalScale
  rw [mul_min_of_nonneg _ _ (by norm_num : 0≤(2:ℝ))]
  apply le_min
  · apply (min_le_left ..).trans
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (Nat.cast_nonneg _),mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    push_cast
    linarith only [Nat.cast_nonneg (α:=ℝ) V]
  · apply (min_le_right ..).trans
    unfold outerShape
    push_cast
    have den:Real.sqrt ((b:ℝ)+1)≤Real.sqrt (2*b+1):=Real.sqrt_le_sqrt (by linarith only [Nat.cast_nonneg (α:=ℝ) b])
    have dpos:0<Real.sqrt ((b:ℝ)+1):=Real.sqrt_pos.mpr (by positivity)
    have h:=div_le_div_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) V) dpos den
    linarith only [h,mul_div_assoc (2:ℝ) (V:ℝ) (Real.sqrt (2*b+1))]

private theorem odd_lift {P:ℕ→ℕ→Prop} (bound:GrowingWindows P) :
    GrowingWindows (fun H n=>P (2*H) (2*n+1)) := by
  obtain ⟨D,dn,fit⟩:=bound
  refine ⟨4*D,by positivity,fun H b V vp=>?_⟩
  have inj: windowCount (fun n=>P (2*H) (2*n+1)) b V ≤ windowCount (P (2*H)) (2*b) (2*V):=by
    apply card_le_card_of_injOn (fun i:ℕ=>2*i+1)
    · intro i hi
      obtain ⟨idx,hit⟩:=mem_filter.mp hi
      have small:=mem_range.mp idx
      exact mem_filter.mpr ⟨mem_range.mpr (show 2*i+1<2*V by omega),by simpa only [show 2*b+(2*i+1)=2*(b+i)+1 by ring] using hit⟩
    · intro i _ j _ eq;change 2*i+1=2*j+1 at eq;omega
  have an:0 ≤ intervalScale b V:=(by norm_num : (0:ℝ)≤1).trans (scale_pos b V vp)
  have h: (2*(H:ℝ)+1)≤2*((H:ℝ)+1):=by linarith
  have short:=fit (2*H) (2*b) (2*V) (by omega)
  push_cast at short
  have ir:(windowCount (fun n=>P (2*H) (2*n+1)) b V:ℝ) ≤ windowCount (P (2*H)) (2*b) (2*V):=by exact_mod_cast inj
  exact ir.trans (short.trans (by
    calc
      _ ≤ D*(2*(H:ℝ)+1)*(2*intervalScale b V) := mul_le_mul_of_nonneg_left (double_scale b V) (by positivity)
      _ ≤ D*(2*((H:ℝ)+1))*(2*intervalScale b V) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h dn) (by positivity)
      _ = _ := by ring))

def primeLattice (t p n:ℕ):Prop:=∃ L:AddSubgroup (Fin n→ℤ),Finite ((Fin n→ℤ) ⧸ L) ∧
    (∀ x:Fin n→ℤ,∃ y∈L,leeWeight (x-y)≤2) ∧ 2*n^2+2*n+1≤L.index+t ∧ p∣L.index

/-- For arbitrary surpluses and all dimension windows, the same single
prime-dependent constant estimate holds for lattice covers whose index is divisible by p. -/
theorem growing_lattice (p:ℕ) (prime:p.Prime) (odd:Odd p) : GrowingWindows (fun t=>primeLattice t p) := by
  classical
  apply (odd_lift (growing_budget p prime odd)).mono
  rintro t n ⟨L,fin,cover,lim,dv⟩
  let G:=(Fin n→ℤ) ⧸ L
  let : Fintype G:=Fintype.ofFinite _
  let φ:(Fin n→ℤ)→+G:=QuotientAddGroup.mk' L
  let g (i:Fin n):G:=φ (Pi.single i 1)
  have full:leeOne g+leeOne g=univ:=eq_univ_of_forall (fun x=>by
    obtain ⟨v,rfl⟩:=QuotientAddGroup.mk'_surjective L x
    obtain ⟨y,hy,small⟩:=cover v
    have z:φ y=0:=(QuotientAddGroup.eq_zero_iff y).mpr hy
    simpa only [map_sub,z,sub_zero] using radius_two_image φ small)
  have ord:Fintype.card G=L.index:=by rw [AddSubgroup.index_eq_card,Nat.card_eq_fintype_card]
  have cap:(2*n+1)^2≤2*L.index+2*t:=by nlinarith only [lim]
  have le:=leeOne_size g
  exact ⟨_,le,_,⟨G,inferInstance,inferInstance,inferInstance,leeOne g,full,rfl,ord,(Nat.pow_le_pow_left le 2).trans cap⟩,cap,dv⟩

#print axioms growing_lattice
end Green33UniformSizeWindows
