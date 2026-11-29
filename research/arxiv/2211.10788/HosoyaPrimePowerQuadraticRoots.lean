import HosoyaQuarticRootObstruction
import HosoyaNonmonicLocalWitnesses

/-! At a prime-power leading coefficient the local roots of a quadratic
force an integral root. The monic auxiliary quadratic finds both rational
roots and one prime-power test clears a denominator. -/
namespace Arxiv.«2211.10788».LeadingCoefficient
open Polynomial PrimeFibre RootObstruction
noncomputable section

private theorem power_split {p e : ℕ} (hp : p.Prime) (u v : ℤ)
    (h : ((p^(e+e):ℕ):ℤ) ∣ u*v) :
    ((p^e:ℕ):ℤ) ∣ u ∨ ((p^e:ℕ):ℤ) ∣ v := by
  by_cases zu : u=0
  · simp [zu]
  by_cases zv : v=0
  · simp [zv]
  rw [Int.natCast_dvd,Int.natCast_dvd]
  rw [Int.natCast_dvd,Int.natAbs_mul] at h
  have a := Int.natAbs_ne_zero.mpr zu
  have b := Int.natAbs_ne_zero.mpr zv
  rw [hp.pow_dvd_iff_le_factorization (Nat.mul_ne_zero a b),Nat.factorization_mul a b,
    Finsupp.add_apply] at h
  rw [hp.pow_dvd_iff_le_factorization a,hp.pow_dvd_iff_le_factorization b]
  omega

theorem prime_power_quadratic {p : ℕ} (hp : p.Prime) (e : ℕ) (b c : ℤ)
    (localRoots : ∀ m : ℕ, 0<m → ∃ x : ℤ, (m:ℤ) ∣ (p^e:ℕ)*x^2+b*x+c) :
    ∃ x : ℤ, ((p^e:ℕ):ℤ)*x^2+b*x+c=0 := by
  let a : ℤ := (p^e:ℕ)
  have nz : a≠0 := by dsimp [a];exact_mod_cast (pow_ne_zero e hp.ne_zero)
  let g : ℤ[X] := X^2+(C b*X+C (a*c))
  have mon : g.Monic := by
    apply monic_X_pow_add
    compute_degree; norm_num
  have deg : g.natDegree=2 := by dsimp [g];compute_degree <;> norm_num
  have val (z : ℤ) : g.eval z=z^2+b*z+a*c := by simp [g,add_assoc]
  obtain ⟨s,hs⟩ : ∃ s : ℤ, g.eval s=0 := by
    by_contra! no
    obtain ⟨q,_,prime,bad⟩ := obstruction_prime_above mon (by omega) (by omega) no 1
    obtain ⟨x,hx⟩ := localRoots q prime.pos
    have dv : (q:ℤ)∣g.eval (a*x) := by
      rw [val,show (a*x)^2+b*(a*x)+a*c=a*(a*x^2+b*x+c) by ring]
      exact dvd_mul_of_dvd_right hx a
    apply bad ((a*x:ℤ):ZMod q)
    rw [eval₂_at_intCast]
    change ((g.eval (a*x):ℤ):ZMod q)=0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr dv
  rw [val] at hs
  let t := -b-s
  have ht : t^2+b*t+a*c=0 := by dsimp [t];linear_combination hs
  have fac (z : ℤ) : (a*z-s)*(a*z-t)=a*(a*z^2+b*z+c) := by
    dsimp [t];linear_combination -hs
  obtain ⟨x,hx⟩ := localRoots (p^(e+e)) (pow_pos hp.pos _)
  have d := power_split hp (a*x-s) (a*x-t) (by rw [fac];exact dvd_mul_of_dvd_right hx a)
  have solve (z : ℤ) (hz : z^2+b*z+a*c=0) (d : a∣a*x-z) :
      ∃ j : ℤ, a*j^2+b*j+c=0 := by
    have az : a∣z := (dvd_sub_right (dvd_mul_right a x)).mp d
    obtain ⟨j,eq⟩ := az
    have prod : a*(a*j^2+b*j+c)=0 := by
      rw [eq] at hz
      linear_combination hz
    exact ⟨j,(mul_eq_zero.mp prod).resolve_left nz⟩
  exact d.elim (solve s hs) (solve t ht)

#print axioms prime_power_quadratic
end
end Arxiv.«2211.10788».LeadingCoefficient
