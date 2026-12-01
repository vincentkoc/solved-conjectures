import CunninghamJonesNormalizedFold

/-! The geometric compression bounds on a reflected Jones witness, written
in the integer coefficients used by the finite search. -/

namespace CunninghamChain.CyclicJones.SmoothFold
open Finset Polynomial
open scoped Polynomial

def cost (D s : ℕ) (C : ℤ) (i : ℕ) (x y : ℤ) :=
  weight D s C i*(x-1).natAbs^2+weight D s C (-1-(i:ℤ))*(y-1).natAbs^2

def spent (D s : ℕ) (C : ℤ) (g : ℤ[X]) (j n : ℕ) :=
  ∑ i ∈ range n,cost D s C i (g.coeff i) (g.coeff (j-i))

theorem one_coefficient {N : ℕ} [NeZero N] (H : Cyc ℤ N) (norm : H*scale (-1) H=341^2)
    (C z : ℤ) (inv : ∀ x u : ZMod N,H.coeff (x+960*u*(x-C))=H.coeff x) :
    orbitSize (period N) C z*(H.coeff (z:ZMod N)).natAbs≤341 := by
  let D := period N
  let s := orbitSize D C z
  have sd : s∣D := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)
  have sn : s∣N := sd.trans ⟨width N,by rw [mul_comm,factor_period]⟩
  let Q := N/s
  have prod : N=Q*s := (Nat.div_mul_cancel sn).symm
  have qpos : 0<Q := by
    by_contra le
    have zero : Q=0 := Nat.eq_zero_of_not_pos le
    rw [zero,zero_mul] at prod
    exact NeZero.ne N prod
  let : NeZero Q := ⟨qpos.ne'⟩
  have e := folded_marks (I:=Unit) prod H norm C inv (fun _ => z) (fun _ _ _ => Subsingleton.elim ..)
  rw [Fintype.sum_unique] at e
  have fw : foldWeight N Q s C z=s^2 := (weight_eq (N:=N) sd C z).trans (if_pos (dvd_refl s))
  change (foldWeight N Q s C z:ℤ)*(H.coeff (z:ZMod N))^2≤116281 at e
  rw [fw,Nat.cast_pow] at e
  have bound : ((s:ℤ)*|(H.coeff (z:ZMod N))|)^2≤341^2 := by
    rw [mul_pow,sq_abs]
    exact e
  have h : (s:ℤ)*|(H.coeff (z:ZMod N))|≤341 := by nlinarith
  rw [←Int.natCast_natAbs] at h
  change s*(H.coeff (z:ZMod N)).natAbs≤341
  exact_mod_cast h

structure Window (D w : ℕ) (C : ℤ) (g : ℤ[X]) (j : ℕ) : Prop where
  left : ∀ i≤j, orbitSize D C i*(g.coeff i-1).natAbs≤341
  right : ∀ i≤j, orbitSize D C (-1-(i:ℤ))*(g.coeff (j-i)-1).natAbs≤341
  budget : ∀ s, s∣D → ∀ n, 2*n≤w → spent D s C g j n≤116281

theorem smooth_window {a b c j : ℕ} (deg : j+1=30*smoothPart a b c)
    (g : ℤ[X]) (gd : g.natDegree≤j) (gs : g.eval 1=(342:ℤ)+j)
    (corr : g*reflect j g=jonesSumPolynomial 342 j*reflect j (jonesSumPolynomial 342 j)) :
    ∃ C : Fin (period (j+1)), Window (period (j+1)) (width (j+1)) C.val g j := by
  let N := j+1
  let H := foldPoly N g-ones N
  have mass := full_mark_mass g gd gs corr
  obtain ⟨cen,old⟩ := smooth_coefficient_cosets deg g gd gs corr
  obtain ⟨C,inv⟩ := reduce_center H cen old
  let c₀ : ℤ := C.val
  have ci : ∀ x u : ZMod N,H.coeff (x+960*u*(x-(c₀:ZMod N)))=H.coeff x := by
    simpa [c₀] using inv
  have each (i : ℕ) (hi : i≤j) :
      H.coeff (i:ZMod N)=g.coeff i-1 ∧ H.coeff (-1-(i:ZMod N))=g.coeff (j-i)-1 := by
    have val := ZMod.val_natCast_of_lt (show i<N by dsimp [N];omega)
    have neg : (-1-(i:ZMod N)).val=j-i := by
      rw [ZMod.val_sub (by rw [ZMod.val_neg_one,val];exact hi),ZMod.val_neg_one,val]
    simp only [H,AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,ones_coeff]
    rw [fold_coeff g gd _,fold_coeff g gd _,val,neg]
    exact ⟨rfl,rfl⟩
  refine ⟨C,?_,?_,?_⟩
  · intro i hi
    have h := one_coefficient H mass c₀ i ci
    simpa only [Int.cast_natCast,(each i hi).1] using h
  · intro i hi
    have h := one_coefficient H mass c₀ (-1-(i:ℤ)) ci
    simpa only [Int.cast_sub,Int.cast_neg,Int.cast_one,Int.cast_natCast,(each i hi).2] using h
  · intro s sd n small
    obtain ⟨v,hv⟩ := sd
    have sD : s∣period N := ⟨v,hv⟩
    have sn : s∣N := sD.trans ⟨width N,by rw [mul_comm,factor_period]⟩
    have prod := (Nat.div_mul_cancel sn).symm
    have vpos : 0<v := Nat.pos_of_ne_zero (fun vz => (period_pos (Nat.succ_pos j)).ne' (by simpa [vz] using hv))
    have sp : 0<s := Nat.pos_of_dvd_of_pos sD (period_pos (Nat.succ_pos j))
    have eqQ : N/s=width N*v := by
      apply Nat.eq_of_mul_eq_mul_left sp
      rw [Nat.mul_div_cancel' sn]
      calc
        N = width N*period N := (factor_period N).symm
        _ = width N*(s*v) := congrArg (width N*·) hv
        _ = s*(width N*v) := by ring
    have qpos : 0<N/s := eqQ ▸ Nat.mul_pos (width_pos N) vpos
    let : NeZero (N/s) := ⟨qpos.ne'⟩
    have ww : width N≤N/s := eqQ ▸ Nat.le_mul_of_pos_right _ vpos
    have h := two_sided_fold prod (small.trans ww) H mass c₀ ci
    have leN : width N≤N := Nat.le_of_dvd (Nat.succ_pos j) (Nat.gcd_dvd_right ..)
    have costEq : (spent (period N) s c₀ g j n:ℤ)=
        ∑ k ∈ range n, ((foldWeight N (N/s) s c₀ k:ℤ)*(H.coeff (k:ZMod N))^2+
          (foldWeight N (N/s) s c₀ (-1-(k:ℤ)):ℤ)*(H.coeff (-1-(k:ZMod N)))^2) := by
      unfold spent cost
      push_cast
      apply sum_congr rfl
      intro k hk
      have kj : k≤j := by have := mem_range.mp hk;dsimp [N] at leN;omega
      rw [weight_eq sD,weight_eq sD,(each k kj).1,(each k kj).2]
      simp [sq_abs]
    exact_mod_cast costEq.trans_le h

#print axioms one_coefficient
#print axioms smooth_window
end CunninghamChain.CyclicJones.SmoothFold
