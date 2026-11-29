import CunninghamJonesAuxiliaryVandermonde

/-! An integral resultant controls the separation of a full set of simple roots. -/
namespace CunninghamChain.JonesDiscriminant
open Polynomial Finset
open scoped Polynomial

private theorem separation_square {d : ℕ} (z : Fin d → ℂ) :
    (∏ i,∏ j ∈ univ.erase i,‖z i-z j‖)=(separation z)^2 := by
  classical
  let e := fun i j : Fin d => if i<j then ‖z j-z i‖ else 1
  have cell (i j : Fin d) : (if j≠i then ‖z i-z j‖ else 1)=e i j*e j i := by
    rcases lt_trichotomy i j with h|rfl|h
    · simp [e,h,h.ne',h.not_gt,norm_sub_rev (z j) (z i)]
    · simp [e]
    · simp [e,h,h.ne,h.not_gt]
  have row (i : Fin d) : (∏ j ∈ univ.erase i,‖z i-z j‖)=(∏ j,e i j)*(∏ j,e j i) := by
    rw [←prod_mul_distrib]
    calc
      _ = ∏ j,if j≠i then ‖z i-z j‖ else 1 := by
        rw [←prod_filter]
        congr 1
        ext j
        simp [ne_comm]
      _ = _ := prod_congr rfl (fun j _ => cell i j)
  simp only [row,prod_mul_distrib]
  rw [prod_comm (f:=fun i j => e j i),sq]
  rfl

theorem integer_separation {F : ℤ[X]} (mon : F.Monic) {d : ℕ}
    (z : Fin d → ℂ) (inj : Function.Injective z)
    (roots : (F.map (Int.castRingHom ℂ)).roots=univ.val.map z) :
    1 ≤ separation z := by
  classical
  let f := Int.castRingHom ℂ
  let G := F.map f
  have gm : G.Monic := mon.map f
  have gr : G.roots=univ.val.map z := roots
  have fact : G = ∏ i : Fin d,(X-C (z i)) := by
    rw [(IsAlgClosed.splits G).eq_prod_roots_of_monic gm,gr,Multiset.map_map]
    rfl
  have vals (i : Fin d) : G.derivative.eval (z i)=∏ j ∈ univ.erase i,(z i-z j) := by
    have fac := univ.mul_prod_erase (fun j => X-C (z j)) (mem_univ i)
    rw [fact,←fac,derivative_mul,eval_add,eval_mul,eval_mul]
    simp [eval_prod]
  let D := resultant F F.derivative F.natDegree F.derivative.natDegree
  have det : f D = ∏ i : Fin d,G.derivative.eval (z i) := by
    have deriv : F.derivative.map f=G.derivative := (derivative_map _ _).symm
    have dg : G.natDegree=F.natDegree := mon.natDegree_map _
    have dd : G.derivative.natDegree≤F.derivative.natDegree := by rw [←deriv];exact natDegree_map_le
    change f (resultant F F.derivative F.natDegree F.derivative.natDegree)=_
    rw [←resultant_map_map,deriv,←dg]
    change resultant G G.derivative G.natDegree F.derivative.natDegree=_
    rw [resultant_eq_prod_eval _ _ _ dd (IsAlgClosed.splits G),gm.leadingCoeff,one_pow,one_mul,
      gr,Multiset.map_map]
    rfl
  have norm : ‖f D‖=(separation z)^2 := by
    rw [det,norm_prod]
    simp only [vals,norm_prod]
    exact separation_square z
  have nz : 0<separation z := by
    rw [separation_eq_det]
    exact norm_pos_iff.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr inj)
  have dn : D≠0 := by
    intro h
    rw [h,map_zero,norm_zero] at norm
    nlinarith
  have lower : 1≤‖f D‖ := by
    change (1:ℝ)≤‖(D:ℂ)‖
    rw [Complex.norm_intCast,←Int.cast_abs]
    exact_mod_cast (show (1:ℤ)≤|D| by have := abs_pos.mpr dn;omega)
  rw [norm] at lower
  nlinarith

#print axioms integer_separation
end CunninghamChain.JonesDiscriminant
