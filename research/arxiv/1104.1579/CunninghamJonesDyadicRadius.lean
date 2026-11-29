import CunninghamJonesFactorAtOne

/-! A strict root radius and evaluation bound for the Jones family. -/
namespace CunninghamChain.JonesDyadic
open Polynomial
open scoped Polynomial

theorem constant_relation {t : ℕ} (ht : Odd t) :
    3*jonesConstant t = 2*(2^t+1) := by
  have h : 3∣2^t+1 := by simpa using ht.nat_add_dvd_pow_add_pow 2 1
  unfold jonesConstant
  have := Nat.div_mul_cancel h
  omega

theorem root_radius {t j k : ℕ} (ht : 3≤t) (ho : Odd t) (hk : t<k*j)
    {z : ℂ} (hz : ((jonesSumPolynomial (jonesConstant t) j).map (Int.castRingHom ℂ)).IsRoot z) :
    ‖z‖ < 2^k := by
  let m := jonesConstant t
  have rel := constant_relation ho
  have ht8 : 2^3≤2^t := Nat.pow_le_pow_right (by decide) ht
  have hm : 2≤ m := by dsimp [m]; omega
  have mlt : 2*m<2^(t+1) := by dsimp [m];rw [pow_succ];omega
  let f := Int.castRingHom ℂ
  have e := congrArg (fun p : ℂ[X] => p.eval z) (jones_geometric_map f m j)
  change ((jonesSumPolynomial m j).map f).eval z=0 at hz
  have eq : 0=z^(j+1)+((m:ℂ)-1)*z-m := by
    simpa only [eval_mul,eval_sub,eval_pow,eval_X,eval_one,eval_C,eval_add,hz,mul_zero,f,
      Int.coe_castRingHom,Int.cast_natCast] using e
  have he : z^(j+1)=(m:ℂ)-((m:ℂ)-1)*z := by linear_combination -eq
  have sep := (jones_root_distance hm hz).1
  have size : (2:ℝ)≤ m := by exact_mod_cast hm
  have nm : ‖(m:ℂ)-1‖=(m:ℝ)-1 := by
    rw [←Complex.ofReal_natCast,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (by linarith)]
  have up := norm_sub_le (m:ℂ) (((m:ℂ)-1)*z)
  rw [←he,norm_pow,norm_mul,nm,Complex.norm_natCast,pow_succ] at up
  have crude : ‖z‖^j≤2*(m:ℝ) := by
    apply le_of_mul_le_mul_right (a:=‖z‖) _ (by linarith)
    nlinarith [mul_nonneg (show (0:ℝ)≤ m by positivity) (sub_nonneg.mpr sep.le)]
  have p := Nat.pow_le_pow_right (n:=2) (by decide) (show t+1≤k*j by omega)
  have lt : ‖z‖^j < ((2:ℝ)^k)^j := by
    rw [←pow_mul]
    exact crude.trans_lt (by exact_mod_cast (mlt.trans_le p))
  by_contra! h
  exact lt.not_ge (pow_le_pow_left₀ (by positivity) h _)

private theorem prod_bound (s : Multiset ℂ) {R : ℝ} (hr : 0<R)
    (h : ∀ z∈s, ‖(-2:ℂ)-z‖<R) :
    ‖(s.map (fun z => (-2:ℂ)-z)).prod‖ ≤ R^s.card ∧
      (0<s.card → ‖(s.map (fun z => (-2:ℂ)-z)).prod‖ < R^s.card) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    have l := h z (Multiset.mem_cons_self ..)
    have r := (ih fun a ha => h a (Multiset.mem_cons_of_mem ha)).1
    have H := mul_lt_mul_of_lt_of_le_of_nonneg_of_pos l r (norm_nonneg _) (pow_pos hr s.card)
    simp only [Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons,norm_mul,pow_succ]
    rw [mul_comm (R^s.card) R]
    exact ⟨H.le,fun _ => H⟩

theorem evaluation_upper {t j k : ℕ} (ht : 3≤t) (ho : Odd t) (hk : t<k*j)
    {A : ℤ[X]} (ha : A.Monic) (ad : 0<A.natDegree)
    (dv : A∣jonesSumPolynomial (jonesConstant t) j) :
    (A.eval (-2)).natAbs < 2^((k+1)*A.natDegree) := by
  let f := Int.castRingHom ℂ
  let G := A.map f
  have hd : G.roots.card=A.natDegree :=
    (IsAlgClosed.splits G).natDegree_eq_card_roots.symm.trans (ha.natDegree_map _)
  have k1 : 1≤k := by
    by_contra! he
    have hk0 : k=0 := by omega
    simp [hk0] at hk
  have k2 : (2:ℝ)≤2^k := by exact_mod_cast (Nat.pow_le_pow_right (n:=2) (by decide) k1 : 2^1≤2^k)
  have b := (prod_bound G.roots (R:=(2:ℝ)^(k+1)) (by positivity) (fun z hz => by
    have rad := root_radius ht ho hk ((isRoot_of_mem_roots hz).dvd (Polynomial.map_dvd f dv))
    have tri := norm_sub_le (-2:ℂ) z
    norm_num at tri
    rw [pow_succ]
    linarith)).2 (by rwa [hd])
  have val := (IsAlgClosed.splits G).eval_eq_prod_roots_of_monic (ha.map f) (-2:ℂ)
  rw [←val,hd,←pow_mul] at b
  have ev : G.eval (-2)=f (A.eval (-2)) := by
    simpa only [map_neg,map_ofNat,G] using (eval_map_apply (p:=A) (f:=f) (-2:ℤ))
  rw [ev] at b
  exact_mod_cast (by simpa [f,Complex.norm_intCast] using b :
    ((A.eval (-2)).natAbs:ℝ)<2^((k+1)*A.natDegree))

#print axioms root_radius
#print axioms evaluation_upper
end CunninghamChain.JonesDyadic
