import HosoyaPrimePolynomialRoots
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-! A monic cubic with an integral root and no unit root at precisely the
multiples of one prescribed even power of two. -/
namespace Arxiv.«2211.10788».PrimeFibre
open Polynomial

noncomputable def depthCubic (h : ℕ) : ℤ[X] := (X-C 2)*((X-C 1)^2+C (2^(2*h+1)))

theorem depthCubic_monic_degree (h : ℕ) : (depthCubic h).Monic ∧ (depthCubic h).natDegree=3 := by
  constructor
  · apply (monic_X_sub_C (2:ℤ)).mul
    apply Monic.add_of_left ((monic_X_sub_C (1:ℤ)).pow 2)
    rw [degree_pow,degree_X_sub_C]
    exact degree_C_le.trans_lt (by norm_num)
  · unfold depthCubic
    compute_degree <;> norm_num

theorem depthCubic_eval (h : ℕ) (z : ℤ) :
    (depthCubic h).eval z = (z-2)*((z-1)^2+2^(2*h+1)) := by simp [depthCubic]

private theorem no_square_residue {t : ℤ} (ne : t ≠ 0) (z : ℤ) :
    ¬4*t^2 ∣ z^2+2*t^2 := by
  intro hz
  have sq : t^2 ∣ z^2 := by
    have total := (dvd_mul_left (t^2) 4).trans hz
    simpa using dvd_sub total (dvd_mul_left (t^2) 2)
  obtain ⟨w,rfl⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2≠0)).mp sq
  obtain ⟨k,hk⟩ := hz
  have prod : t^2*(w^2+2)=t^2*(4*k) := by linear_combination hk
  have div : (4:ℤ) ∣ w^2+2 := ⟨k,mul_left_cancel₀ (pow_ne_zero _ ne) prod⟩
  have mod := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr div
  push_cast at mod
  exact (by decide +kernel : ∀ y : ZMod 4, y^2+2≠0) _ mod

theorem depthCubic_bad (h : ℕ) : ¬UnitRoot (depthCubic h) (2^(2*h+2)) := by
  rintro ⟨z,unit,hit⟩
  let t : ℤ := 2^h
  have ne : t ≠ 0 := by dsimp [t];positivity
  have p2 : (2:ℤ)^(2*h+2)=4*t^2 := by dsimp [t];rw [pow_add,pow_mul'];ring
  have p1 : (2:ℤ)^(2*h+1)=2*t^2 := by dsimp [t];rw [pow_succ,pow_mul'];ring
  have u2 : IsCoprime z (2:ℤ) := unit.of_isCoprime_of_dvd_right (by
    push_cast
    exact dvd_pow_self _ (by omega))
  have zu := root_class_unit (show z-2 ≡ z [ZMOD (2:ℤ)] from Int.modEq_iff_dvd.mpr ⟨1,by ring⟩) u2
  have cop := (zu.pow_right (n:=2*h+2)).symm
  rw [Nat.cast_pow,Nat.cast_ofNat,depthCubic_eval] at hit
  have reduced := cop.dvd_of_dvd_mul_left hit
  rw [p2,p1] at reduced
  exact no_square_residue ne _ reduced

theorem depthCubic_test (h : ℕ) {m : ℕ} (mp : 0 < m) :
    UnitRoot (depthCubic h) m ↔ ¬2^(2*h+2) ∣ m := by
  constructor
  · rintro ⟨x,u,hit⟩ dv
    have dvi : ((2^(2*h+2):ℕ):ℤ) ∣ m := by exact_mod_cast dv
    exact depthCubic_bad h ⟨x,u.of_isCoprime_of_dvd_right dvi,dvi.trans hit⟩
  · intro good
    induction m using Nat.recOnPrimeCoprime with
    | zero => omega
    | prime_pow p e pp =>
      by_cases eq : p=2
      · subst p
        have small : e ≤ 2*h+1 := by
          by_contra! no
          exact good (pow_dvd_pow _ (by omega))
        refine ⟨1,isCoprime_one_left,?_⟩
        rw [depthCubic_eval]
        simpa using (pow_dvd_pow (2:ℤ) small)
      · have cp := (Nat.coprime_primes Nat.prime_two pp).mpr (Ne.symm eq)
        refine ⟨2,by simpa only [Nat.cast_ofNat,Nat.cast_pow] using (cp.pow_right e).isCoprime,?_⟩
        simp [depthCubic_eval]
    | coprime a b a1 b1 cp ia ib =>
      exact join_unit_roots cp (ia (by omega) (fun dv => good (dv.trans (dvd_mul_right ..))))
        (ib (by omega) (fun dv => good (dv.trans (dvd_mul_left ..))))

#print axioms depthCubic_monic_degree
#print axioms depthCubic_test
end Arxiv.«2211.10788».PrimeFibre
