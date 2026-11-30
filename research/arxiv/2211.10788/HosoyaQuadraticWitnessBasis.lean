import HosoyaQuadraticCongruenceVector

/-! A determinant-p basis with both vectors short for a nonsquare discriminant. -/
namespace HosoyaQuadraticWitness

private theorem norm_nonzero {D : ℕ} (ns : ¬IsSquare D) {x y : ℤ} (yp : 0<y) :
    x^2-(D:ℤ)*y^2≠0 := by
  intro eq
  apply ns
  apply Rat.isSquare_natCast_iff.mp
  refine ⟨(x:ℚ)/y,?_⟩
  have h : x^2=(D:ℤ)*y^2 := sub_eq_zero.mp eq
  have h' : (x:ℚ)^2=(D:ℚ)*(y:ℚ)^2 := by exact_mod_cast h
  have nz : (y:ℚ)≠0 := by exact_mod_cast yp.ne'
  field_simp
  nlinarith only [h']

private theorem norm_divisible {p r D : ℕ} {x y : ℤ} (v : Vector p r x y)
    (res : (r:ℤ)^2 ≡ (D:ℤ) [ZMOD (p:ℤ)]) : (p:ℤ)∣x^2-(D:ℤ)*y^2 := by
  have h := ((v.congruence.pow 2).trans (by
    rw [mul_pow];exact res.mul_right (y^2) : ((r:ℤ)*y)^2 ≡ (D:ℤ)*y^2 [ZMOD (p:ℤ)]))
  simpa only [Int.modEq_iff_dvd] using h.symm

private theorem height_lower {p r D : ℕ} {x y : ℤ} (v : Vector p r x y)
    (ns : ¬IsSquare D) (res : (r:ℤ)^2 ≡ (D:ℤ) [ZMOD (p:ℤ)]) :
    (p:ℤ)≤(D+1)*(x^2+y^2) := by
  have nz := norm_nonzero ns (x:=x) v.positive
  have d := norm_divisible v res
  have da : (p:ℤ)∣|x^2-(D:ℤ)*y^2| := by
    rcases le_total 0 (x^2-(D:ℤ)*y^2) with s|s
    · rwa [abs_of_nonneg s]
    · rwa [abs_of_nonpos s,dvd_neg]
  have lower := Int.le_of_dvd (abs_pos.mpr nz) da
  rcases le_total 0 (x^2-(D:ℤ)*y^2) with sign|sign
  · rw [abs_of_nonneg sign] at lower
    nlinarith only [lower,mul_nonneg (Int.natCast_nonneg D) (sq_nonneg x),
      mul_nonneg (Int.natCast_nonneg D) (sq_nonneg y),sq_nonneg y]
  · rw [abs_of_nonpos sign] at lower
    nlinarith only [lower,mul_nonneg (Int.natCast_nonneg D) (sq_nonneg x),sq_nonneg x,sq_nonneg y]

def basisSize (D p : ℕ) := 2*(D+2)*(p.sqrt+1)

theorem short_basis {p r D : ℕ} (pr : p.Prime) (ns : ¬IsSquare D)
    (res : (r:ℤ)^2 ≡ (D:ℤ) [ZMOD (p:ℤ)]) :
    ∃ x y u v : ℤ, Vector p r x y ∧ x*v-y*u=p ∧
      u ≡ (r:ℤ)*v [ZMOD (p:ℤ)] ∧ |u|≤basisSize D p ∧ |v|≤basisSize D p := by
  obtain ⟨x,y,h⟩ := short_vector pr r
  let L := x^2+y^2
  have lp : 0<L := by dsimp [L];nlinarith only [sq_nonneg x,h.positive,sq_pos_of_pos h.positive]
  obtain ⟨a,b,bez⟩ := h.primitive
  let u₀ := -b*p
  let v₀ := a*p
  let dot := x*u₀+y*v₀
  let z := dot/L
  let u := u₀-z*x
  let v := v₀-z*y
  have determinant : x*v-y*u=(p:ℤ) := by
    dsimp only [u,v,u₀,v₀];linear_combination (p:ℤ)*bez
  have reduced : x*u+y*v=dot%L := by
    have div := Int.emod_add_ediv_mul dot L
    dsimp only [u,v,z,dot,L] at *;linear_combination -div
  have low : 0≤x*u+y*v := reduced ▸ Int.emod_nonneg _ lp.ne'
  have high : x*u+y*v<L := reduced ▸ Int.emod_lt_of_pos _ lp
  have detNorm : L*(u^2+v^2)=(p:ℤ)^2+(x*u+y*v)^2 := by rw [←determinant];dsimp [L];ring
  have pbound := height_lower h ns res
  change (p:ℤ)≤(D+1)*L at pbound
  have p2 := pow_le_pow_left₀ (Int.natCast_nonneg p) pbound 2
  have dot2 := pow_le_pow_left₀ low high.le 2
  have budget : u^2+v^2≤((D+1)^2+1)*L := by
    apply (mul_le_mul_iff_right₀ lp).mp
    nlinarith only [detNorm,p2,dot2]
  let H : ℤ := (p.sqrt:ℤ)+1
  have xx : x^2≤H^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) h.shortX 2
  have yy : y^2≤H^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg y) h.shortY 2
  have Lhi : L≤2*H^2 := by dsimp [L];linarith
  have coeff : (D+1:ℤ)^2+1≤2*(D+2:ℤ)^2 := by nlinarith [Int.natCast_nonneg D,sq_nonneg (D:ℤ)]
  have budget' : u^2+v^2≤(basisSize D p:ℤ)^2 := by
    apply budget.trans
    have bnd := mul_le_mul coeff Lhi lp.le (by positivity)
    dsimp [basisSize,H] at *;nlinarith only [bnd]
  have hs (w : ℤ) (le : w^2≤(basisSize D p:ℤ)^2) : |w|≤basisSize D p := by
    by_contra! bigger
    exact (not_lt_of_ge le) (by simpa only [sq_abs] using pow_lt_pow_left₀ bigger (Int.natCast_nonneg _) (by decide : 2≠0))
  have pp : (p:ℤ)∣y*((r:ℤ)*v-u) := by
    have a := h.congruence.dvd
    obtain ⟨k,hk⟩ := a
    exact ⟨k*v+1,by linear_combination v*hk+determinant⟩
  have prime := Nat.prime_iff_prime_int.mp pr
  have nd : ¬(p:ℤ)∣y := by intro dv;exact (not_le_of_gt h.below) (Int.le_of_dvd h.positive dv)
  exact ⟨x,y,u,v,h,determinant,Int.modEq_iff_dvd.mpr ((prime.dvd_mul.mp pp).resolve_left nd),
    hs u (by nlinarith only [budget',sq_nonneg v]),hs v (by nlinarith only [budget',sq_nonneg u])⟩

#print axioms short_basis
end HosoyaQuadraticWitness
