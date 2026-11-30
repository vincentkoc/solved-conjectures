import HosoyaQuadraticWitnessBasis
import HosoyaQuadraticAxisApproximation

/-! A bounded positive norm quotient in the same congruence class as a split prime. -/
namespace HosoyaQuadraticWitness

def normBound (D W : ℕ) := 1600*(D+1)^2*(D+2)^2*W^2

private theorem basis_budget {p : ℕ} (pos : 0<p) (D : ℕ) :
    (basisSize D p:ℤ)^2≤16*(D+2:ℤ)^2*p := by
  have h : (p.sqrt:ℤ)^2≤p := by exact_mod_cast Nat.sqrt_le' p
  have pp : (1:ℤ)≤p.sqrt := by exact_mod_cast Nat.sqrt_pos.mpr pos
  have half : ((p.sqrt:ℤ)+1)^2≤4*(p.sqrt:ℤ)^2 :=
    by nlinarith only [pp,mul_nonneg (show (0:ℤ)≤p.sqrt-1 by omega) (show (0:ℤ)≤3*p.sqrt+1 by omega)]
  have budget : ((p.sqrt:ℤ)+1)^2≤4*p := by linarith only [h,half]
  have exp := mul_le_mul_of_nonneg_left budget (sq_nonneg (2*(D+2:ℤ)))
  dsimp [basisSize];nlinarith only [exp]

theorem small_norm {D W p r : ℕ} (ns : ¬IsSquare D) (wp : 0<W) (pr : p.Prime)
    (cop : W.Coprime p) (res : (r:ℤ)^2≡(D:ℤ) [ZMOD (p:ℤ)]) :
    ∃ N : ℕ, 0<N ∧ N≤normBound D W ∧ N≡p [MOD W] ∧
      ∃ x y : ℤ, (p:ℤ)*N=x^2-(D:ℤ)*y^2 := by
  obtain ⟨x,y,u,v,h,det,second,us,vs⟩ := short_basis pr ns res
  let S : ℤ := basisSize D p
  let E := (W:ℤ)*S
  let L := 8*((D:ℤ)+1)*E
  have pp : (0:ℤ)<p := by exact_mod_cast pr.pos
  have w : (0:ℤ)<W := by exact_mod_cast wp
  have sp : 0<S := by dsimp [S,basisSize];positivity
  have ep : 0<E := mul_pos w sp
  have sz : (p.sqrt:ℤ)+1≤S := by dsimp [S,basisSize];nlinarith [Int.natCast_nonneg D,Int.natCast_nonneg p.sqrt]
  obtain ⟨a,b,box,boxY⟩ := axis_approximation pp w det (h.shortX.trans sz)
    (h.shortY.trans sz) us vs L
  let X := (p:ℤ)+W*(a*x+b*u)
  let Y := (W:ℤ)*(a*y+b*v)
  change |L-X|≤2*(W:ℤ)*S at box
  change |Y|≤2*(W:ℤ)*S at boxY
  rw [abs_le] at box
  have yb : |Y|≤2*E := by simpa only [E,mul_assoc] using boxY
  have xlo : 2*((D:ℤ)+1)*E<X := by
    dsimp only [L] at box
    have ew : 2*(W:ℤ)*S=2*E := by dsimp [E];ring
    rw [ew] at box
    nlinarith only [box.2,ep,mul_nonneg (Int.natCast_nonneg D) ep.le]
  have xhi : X≤10*((D:ℤ)+1)*E := by
    dsimp only [L] at box
    have ew : 2*(W:ℤ)*S=2*E := by dsimp [E];ring
    rw [ew] at box
    nlinarith only [box.1,mul_nonneg (Int.natCast_nonneg D) ep.le]
  have xp : 0<X := by nlinarith only [xlo,ep,mul_nonneg (Int.natCast_nonneg D) ep.le]
  have xy : ((D:ℤ)+1)*|Y|<X :=
    (by nlinarith only [mul_le_mul_of_nonneg_left yb (show (0:ℤ)≤D+1 by positivity),xlo])
  have normPos : 0<X^2-(D:ℤ)*Y^2 := by
    have z := pow_lt_pow_left₀ xy (mul_nonneg (by positivity) (abs_nonneg _)) (by decide : 2≠0)
    rw [mul_pow,sq_abs] at z
    have coeff : (D:ℤ)≤(D+1:ℤ)^2 := by nlinarith [sq_nonneg (D:ℤ),Int.natCast_nonneg D]
    nlinarith only [z,mul_le_mul_of_nonneg_right coeff (sq_nonneg Y)]
  have cong : X ≡ (r:ℤ)*Y [ZMOD (p:ℤ)] := by
    have add := ((h.congruence.mul_left a).add (second.mul_left b)).mul_left (W:ℤ)
    exact ((Int.add_modEq_left ..).trans (by convert add using 1; dsimp [Y]; ring))
  have form := (cong.pow 2).trans (by rw [mul_pow];exact res.mul_right (Y^2) :
    ((r:ℤ)*Y)^2≡(D:ℤ)*Y^2 [ZMOD (p:ℤ)])
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp form.symm
  have kp : 0<k := by rw [hk] at normPos;exact pos_of_mul_pos_right normPos pp.le
  let N := k.toNat
  have cast : (N:ℤ)=k := Int.toNat_of_nonneg kp.le
  have eq : (p:ℤ)*N=X^2-(D:ℤ)*Y^2 := by rw [cast,hk]
  have normSize : (p:ℤ)*N≤(10*((D:ℤ)+1)*E)^2 := by
    rw [eq];exact (sub_le_self _ (mul_nonneg (Int.natCast_nonneg D) (sq_nonneg Y))).trans
      (pow_le_pow_left₀ xp.le xhi _)
  have lim := mul_le_mul_of_nonneg_left (basis_budget pr.pos D) (sq_nonneg (10*((D:ℤ)+1)*W))
  have nk : (N:ℤ)≤normBound D W := by
    apply (mul_le_mul_iff_right₀ pp).mp
    dsimp [normBound];dsimp only [E,S] at normSize;nlinarith only [lim,normSize]
  have wc : (W:ℤ)∣(p:ℤ)*((p:ℤ)-N) := by
    refine ⟨-2*p*(a*x+b*u)-W*(a*x+b*u)^2+(D:ℤ)*W*(a*y+b*v)^2,?_⟩
    dsimp only [X,Y] at eq
    linear_combination -eq
  have c : IsCoprime (W:ℤ) (p:ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using cop)
  exact ⟨N,by dsimp [N];omega,by exact_mod_cast nk,
    Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr (c.dvd_of_dvd_mul_left wc)),X,Y,eq⟩

#print axioms small_norm
end HosoyaQuadraticWitness
