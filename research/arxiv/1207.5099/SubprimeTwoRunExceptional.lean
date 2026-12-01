import SubprimeTwoRunReturn

/-! The unbounded cross signatures force an impossible undivided prime in either orientation. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».TwoRun

theorem short_first_coordinate (t w : ℚ) (X : ℚ×ℚ) :
    (((block (-1/2) 1 (1/3)).comp (block t w 1)).apply X).1=w*(X.1+X.2)+2*X.2/3 ∧
    (((block (-1/2) 1 w).comp (block t (1/3) 1)).apply X).1=w*(X.1+3*X.2) := by
  constructor <;> unfold block averageMatrix nodeMatrix LinearPair.comp LinearPair.apply <;> ring

private theorem prime_factor_obstruction {a m : ℕ} (ha : 2≤a) (hm : 2 ≤ m) : ¬(m*a).Prime := by
  intro h
  exact (Nat.not_prime_mul (by omega : m≠1) (by omega : a≠1)) h

theorem cross_left {E p x y a : ℕ} (hE : 0<E) (hp : p=15*E+1) (ha : 2≤a)
    (hdiv : p*a=x+y) (hprime : (y+a).Prime) (t : ℚ)
    (hret : (((block (-1/2) 1 (1/3)).comp (block t (1/(p:ℚ)) 1)).apply (liftPair (x,y)))=
      liftPair (x,y)) : False := by
  have hv := (short_first_coordinate t (1/(p:ℚ)) (liftPair (x,y))).1
  rw [hret] at hv
  change (x:ℚ)=1/(p:ℚ)*((x:ℚ)+y)+2*(y:ℚ)/3 at hv
  have hp' : (p:ℚ)≠0 := by exact_mod_cast (show p≠0 by omega)
  have he : (p:ℚ)*a=(x:ℚ)+y := by exact_mod_cast hdiv
  rw [← he] at hv
  field_simp at hv
  have hv' : 3*(x:ℚ)=3*a+2*y := by linarith only [hv]
  have hi : 3*x=3*a+2*y := by exact_mod_cast hv'
  have hy : y=9*E*a := by subst p; nlinarith only [hdiv,hi]
  rw [hy,show 9*E*a+a=(9*E+1)*a by ring] at hprime
  exact prime_factor_obstruction ha (by omega) hprime

theorem cross_right {E p x y z : ℕ} (hE : 0<E) (hp : p=15*E+1) (hx : 2≤x)
    (hz : z+x=2*y) (hprime : z.Prime) (t : ℚ)
    (hret : (((block (-1/2) 1 (1/(p:ℚ))).comp (block t (1/3) 1)).apply (liftPair (x,y)))=
      liftPair (x,y)) : False := by
  have hv := (short_first_coordinate t (1/(p:ℚ)) (liftPair (x,y))).2
  rw [hret] at hv
  change (x:ℚ)=1/(p:ℚ)*((x:ℚ)+3*y) at hv
  have hp' : (p:ℚ)≠0 := by exact_mod_cast (show p≠0 by omega)
  field_simp at hv
  have hi : x*p=x+3*y := by exact_mod_cast hv
  have hy : y=5*E*x := by subst p; nlinarith only [hi]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hE.ne'
  have he : z=(10*j+9)*x := by nlinarith only [hy,hz]
  rw [he] at hprime
  exact prime_factor_obstruction hx (by omega) hprime

end Arxiv.«1207.5099».TwoRun

#print axioms Arxiv.«1207.5099».TwoRun.cross_left
#print axioms Arxiv.«1207.5099».TwoRun.cross_right
