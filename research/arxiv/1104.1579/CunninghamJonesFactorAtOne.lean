import CunninghamJonesComplementaryOrders

/-! Distance of a Jones root to 1 and the contribution of a monic factor at 1. -/
namespace CunninghamChain
open Polynomial
open scoped Polynomial

theorem jones_root_distance {m j : ℕ} (hm : 2 ≤ m) {z : ℂ}
    (hz : ((jonesSumPolynomial m j).map (Int.castRingHom ℂ)).IsRoot z) :
    1<‖z‖ ∧ ((m:ℝ)-1)*‖1-z‖≤2*‖z‖^(j+1) := by
  let f := Int.castRingHom ℂ
  have e := congrArg (fun p : ℂ[X] => p.eval z) (jones_geometric_map f m j)
  change ((jonesSumPolynomial m j).map f).eval z=0 at hz
  have eq : 0=z^(j+1)+((m:ℂ)-1)*z-m := by
    simpa only [eval_mul,eval_sub,eval_pow,eval_X,eval_one,eval_C,eval_add,hz,mul_zero,f,
      Int.coe_castRingHom,Int.cast_natCast] using e
  have sep : 1<‖z‖ := by
    by_contra! le
    have re := congrArg Complex.re eq
    simp at re
    have hzn : (z^(j+1)).re ≤ 1 := (Complex.re_le_norm _).trans
      (by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) le)
    have hzr := (Complex.re_le_norm z).trans le
    have hr : z.re=1 := by
      have : (2:ℝ) ≤ m := by exact_mod_cast hm
      nlinarith [mul_nonneg (show 0≤(m:ℝ)-2 by linarith) (sub_nonneg.mpr hzr)]
    have hi : z.im=0 := by
      have hs := Complex.sq_norm_sub_sq_re z
      rw [hr] at hs
      nlinarith [sq_nonneg z.im,norm_nonneg z]
    have z1 : z=1 := Complex.ext (by simpa using hr) (by simpa using hi)
    subst z
    apply (show ((m:ℂ)+j)≠0 by exact_mod_cast (show m+j≠0 by omega))
    simpa [f,jonesSumPolynomial,Polynomial.map_sum,eval_finsetSum] using hz
  refine ⟨sep,?_⟩
  have delta : ((m:ℂ)-1)*(1-z)=z^(j+1)-1 := by linear_combination eq
  have nn : (0:ℝ)≤(m:ℝ)-1 := by linarith only [show (2:ℝ) ≤ m by exact_mod_cast hm]
  have nm : ‖(m:ℂ)-1‖=(m:ℝ)-1 := by
    rw [←Complex.ofReal_natCast,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg nn]
  calc ((m:ℝ)-1)*‖1-z‖ = ‖((m:ℂ)-1)*(1-z)‖ := by rw [norm_mul,nm]
       _ = ‖z^(j+1)-1‖ := by rw [delta]
       _ ≤ ‖z‖^(j+1)+1 := by simpa only [norm_pow,norm_one] using norm_sub_le (z^(j+1)) 1
       _ ≤ _ := by linarith only [one_le_pow₀ sep.le (n:=j+1)]

private theorem distance_prod {m j : ℕ} (s : Multiset ℂ)
    (h : ∀ z∈s, ((m:ℝ)-1)*‖1-z‖≤2*‖z‖^(j+1)) (hm : 2 ≤ m) :
    ((m:ℝ)-1)^s.card * ‖(s.map (fun z => 1-z)).prod‖ ≤ 2^s.card*‖s.prod‖^(j+1) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    have lo := h z (Multiset.mem_cons_self ..)
    have hi := ih (fun a ha => h a (Multiset.mem_cons_of_mem ha))
    have nn : 0≤(m:ℝ)-1 := by linarith only [show (2:ℝ) ≤ m by exact_mod_cast hm]
    simpa only [Multiset.map_cons,Multiset.card_cons,Multiset.prod_cons,norm_mul,mul_pow,pow_succ _ s.card,
      mul_assoc,mul_comm,mul_left_comm] using mul_le_mul lo hi (by positivity) (by positivity)

theorem jones_factor_at_one_bound {m j : ℕ} (hm : 2 ≤ m) {A : ℤ[X]} (ha : A.Monic)
    (dv : A∣jonesSumPolynomial m j) :
    (m-1)^A.natDegree*(A.eval 1).natAbs ≤ 2^A.natDegree*(A.coeff 0).natAbs^(j+1) := by
  let f := Int.castRingHom ℂ
  let G := A.map f
  have hg : G.Monic := ha.map f
  have hd : G.roots.card=A.natDegree := (IsAlgClosed.splits G).natDegree_eq_card_roots.symm.trans (ha.natDegree_map _)
  have H := distance_prod G.roots (fun z hz => (jones_root_distance hm
    ((isRoot_of_mem_roots hz).dvd (Polynomial.map_dvd f dv))).2) hm
  have val := (IsAlgClosed.splits G).eval_eq_prod_roots_of_monic hg (1:ℂ)
  rw [hd,←val] at H
  have co := congrArg norm ((IsAlgClosed.splits G).coeff_zero_eq_prod_roots_of_monic hg)
  simp at co
  rw [←co] at H
  have ev : G.eval 1=f (A.eval 1) := by simp [G]
  rw [ev,show G.coeff 0=f (A.coeff 0) from coeff_map ..] at H
  apply Nat.cast_le (α:=ℝ) |>.mp
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one,
    Nat.cast_ofNat,Nat.cast_natAbs,Int.cast_abs,f,Int.coe_castRingHom,Complex.norm_intCast] using H

#print axioms jones_root_distance
#print axioms jones_factor_at_one_bound
end CunninghamChain
