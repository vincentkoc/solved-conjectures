import CunninghamJonesOrbitPowerReduction

/-! Integer specialization of the reduced signed powers in the Jones orbit basis. -/
namespace CunninghamChain.JonesShiftedFour.OrbitExpansion
open Finset Polynomial
noncomputable section

private theorem weighted_bound {n : ℕ} (s : Finset (Fin n)) (c w : Fin n → ℤ)
    {B T : ℤ} (hb : 0≤B) (hw : ∀ j, 0≤w j)
    (cap : ∀ j∈s, c j≠0 → B*w j≤T) :
    B*|∑ j∈s,c j*w j| ≤ (∑ j∈s, |c j|)*T := by
  calc
    _ ≤ B*(∑ j∈s, |c j*w j|) :=
      mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) hb
    _ ≤ _ := by
      rw [mul_sum,sum_mul]
      refine sum_le_sum fun j hj => ?_
      by_cases z : c j=0
      · simp [z]
      rw [abs_mul,abs_of_nonneg (hw j),mul_left_comm]
      exact mul_le_mul_of_nonneg_left (cap j hj z) (abs_nonneg _)

/-- At a sufficiently separated positive sequence, the largest nonzero
coefficient determines whether a bounded signed expansion can vanish. -/
theorem weighted_ne_zero {n : ℕ} {B : ℤ} (hb : 0≤B) (c w : Fin n → ℤ)
    (small : cost c<B) (nonzero : c≠0) (pos : ∀ j, 0<w j)
    (gap : ∀ j t, j<t → B*w j≤w t) : (∑ j,c j*w j)≠0 := by
  classical
  let support := Finset.univ.filter (fun j => c j≠0)
  have hs : support.Nonempty := by
    by_contra! h
    apply nonzero
    ext j
    by_contra v
    have mem : j∈support := by simpa [support] using v
    simp [h] at mem
  let t := support.max' hs
  have ct : c t≠0 := (mem_filter.mp (max'_mem _ hs)).2
  let rest := (univ : Finset (Fin n)).erase t
  have dom := weighted_bound rest c w hb (fun j => (pos j).le) (T:=w t) (by
    intro j hj v
    exact gap j t (lt_of_le_of_ne (le_max' _ _ (by simp [support,v])) (ne_of_mem_erase hj)))
  have rep := sum_erase_add (s:=univ) (fun j => c j*w j) (mem_univ t)
  have recost := sum_erase_add (s:=univ) (fun j => |c j|) (mem_univ t)
  change (∑ j∈rest,c j*w j)+c t*w t=_ at rep
  change (∑ j∈rest,|c j|)+|c t|=cost c at recost
  intro vanish
  rw [vanish] at rep
  rw [show (∑ j∈rest,c j*w j)= -(c t*w t) by linarith,abs_neg,abs_mul,
    abs_of_pos (pos t)] at dom
  have mass : 1≤|c t| := by rcases abs_cases (c t) with a|a <;> omega
  have rem : (∑ j∈rest,|c j|)<B := by omega
  have mul1 : B≤B*|c t| := by simpa using mul_le_mul_of_nonneg_left mass hb
  rw [←mul_assoc] at dom
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right mul1 (pos t).le).trans dom))
    (mul_lt_mul_of_pos_right rem (pos t))

private theorem orbit_growth {b k : ℤ} (sgn : b=1 ∨ b= -1) (hk : 2≤k) :
    ∀ j, 0<(orbitPolynomial b j).eval k ∧
      (k-1)*(orbitPolynomial b j).eval k≤(orbitPolynomial b (j+1)).eval k := by
  intro j
  induction j with
  | zero => simp only [orbitPolynomial,eval_one,eval_add,eval_X,eval_C,mul_one]; omega
  | succ j ih =>
    have p : 0<(orbitPolynomial b (j+1)).eval k := by nlinarith [ih.1,ih.2]
    refine ⟨p,?_⟩
    rw [show j+1+1=j+2 by omega,orbitPolynomial]
    simp only [eval_add,eval_mul,eval_X]
    linarith [ih.1]

private theorem orbit_gap {b k : ℤ} (sgn : b=1 ∨ b= -1) (hk : 2≤k) {i j : ℕ} (hij : i<j) :
    (k-1)*(orbitPolynomial b i).eval k≤(orbitPolynomial b j).eval k := by
  have h := orbit_growth sgn hk
  have mon : Monotone (fun t => (orbitPolynomial b t).eval k) :=
    monotone_nat_of_le_succ fun t => (show (orbitPolynomial b t).eval k≤(k-1)*(orbitPolynomial b t).eval k by
      nlinarith [(h t).1]).trans (h t).2
  exact (h i).2.trans (mon hij)
private theorem cast_weighted {n : ℕ} (b k : ℤ) (c : Fin n → ℤ) (N : ℕ) :
    ((∑ j,c j*(orbitPolynomial b j.val).eval k:ℤ):ZMod N)=basisValue b c (k:ZMod N) := by
  simp only [basisValue,Int.cast_sum,Int.cast_mul]
  refine sum_congr rfl fun j _ => ?_
  congr 1
  exact (eval₂_at_apply (p:=orbitPolynomial b j.val) (Int.castRingHom (ZMod N)) k).symm

/-- A real root in the open unit interval in absolute value rules out
unbounded integer specializations dividing the signed power. -/
theorem parameter_bound_of_root {b s k : ℤ} {n d : ℕ} (hn : 1<n) (hd : 0<d)
    (sgn : b=1 ∨ b= -1) (hs : s=1 ∨ s= -1) (hk : 2≤k)
    (root : ∃ x : ℝ, |x|<1 ∧ (orbitPolynomial b n).eval₂ (Int.castRingHom ℝ) x=0)
    (dv : (orbitPolynomial b n).eval k ∣ k^d+s) : k≤2^d+2 := by
  by_contra! large
  let w : Fin n → ℤ := fun j => (orbitPolynomial b j.val).eval k
  let T := (orbitPolynomial b n).eval k
  obtain ⟨c,mass,rep⟩ := reduced_shift hn sgn hs d
  have nonzero : c≠0 := by
    rintro rfl
    obtain ⟨x,hx,z⟩ := root
    have e : x^d+(s:ℝ)=0 := by simpa [basisValue] using rep ℝ x z
    have sm := pow_lt_one₀ (abs_nonneg x) hx hd.ne'
    rw [←abs_pow,show x^d = -(s:ℝ) by linarith] at sm
    rcases hs with rfl|rfl <;> norm_num at sm
  have pos (j : Fin n) : 0<w j := (orbit_growth sgn hk j.val).1
  have pt : 0<T := (orbit_growth sgn hk n).1
  have ng := weighted_ne_zero (B:=k-1) (by omega) c w (by omega) nonzero pos
    (fun _ _ h => orbit_gap sgn hk h)
  let A := ∑ j,c j*w j
  have cap := weighted_bound univ c w (B:=k-1) (T:=T) (by omega) (fun j => (pos j).le)
    (fun j _ _ => orbit_gap sgn hk j.isLt)
  change (k-1)*|A|≤cost c*T at cap
  have small : |A|<T := by
    by_contra! h
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left h (by omega : 0≤k-1)).trans cap))
      (mul_lt_mul_of_pos_right (by omega) pt)
  have natT : (T.natAbs:ℤ)=T := by rw [Int.natCast_natAbs,abs_of_pos pt]
  have rootMod : (orbitPolynomial b n).eval₂ (Int.castRingHom (ZMod T.natAbs)) (k:ZMod T.natAbs)=0 := by
    change (orbitPolynomial b n).eval₂ _ ((Int.castRingHom (ZMod T.natAbs)) k)=0
    rw [eval₂_at_apply]
    change (T:ZMod T.natAbs)=0
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr
    rw [natT]
  have dz := (ZMod.intCast_zmod_eq_zero_iff_dvd (k^d+s) T.natAbs).mpr (natT.symm ▸ dv)
  have az : (A:ZMod T.natAbs)=0 := by
    change ((∑ j,c j*(orbitPolynomial b j.val).eval k:ℤ):ZMod T.natAbs)=0
    rw [cast_weighted,←rep _ _ rootMod]
    push_cast at dz
    exact dz
  have divides := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp az
  rw [natT] at divides
  have le := Int.le_of_dvd (abs_pos.mpr ng) ((dvd_abs T A).mpr divides)
  exact (not_lt_of_ge le small)

#print axioms weighted_ne_zero
#print axioms parameter_bound_of_root
end
end CunninghamChain.JonesShiftedFour.OrbitExpansion
