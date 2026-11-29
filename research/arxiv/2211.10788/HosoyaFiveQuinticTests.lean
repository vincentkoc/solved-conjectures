import HosoyaQuinticPrimeTests

/-! The prime five passes unscaled quintic tests without an integer parameter. -/
namespace Arxiv.«2211.10788».QuinticIndex
open CongruenceClosure ProgressionClosure AlmostPrimeClosure QuadraticIndex

private theorem five_fibre (z : ℤ) (hit : signed z=5) : z=2 ∨ z= -3 := by
  have bd := signed_index_bound z
  rw [hit] at bd
  have up : z≤7 := by omega
  have lo : -7≤z := by omega
  interval_cases z <;> revert hit <;> decide +kernel

private theorem misses_negative_five {a : ℕ} (pos : 0<a) (x : ℤ) : fibre a x≠ -5 := by
  intro eq
  have div : x^2+x+1∣(5:ℤ) := by
    refine ⟨-(x^3+a),?_⟩
    unfold fibre at eq
    linarith only [eq]
  have le := Int.le_of_dvd (by decide : 0<(5:ℤ)) div
  have sq : (2*x+1)^2≤17 := by linarith only [le]
  have up : x≤1 := by
    by_contra! bad
    nlinarith [sq_nonneg (x-2),show (2:ℤ)≤x by omega]
  have lo : -2≤x := by
    by_contra! bad
    nlinarith [sq_nonneg (x+3),show x≤ -3 by omega]
  interval_cases x <;> norm_num [fibre] at eq <;> omega

/-- For odd constants the complete prime-parameter tests for the prime five
have exactly the same arithmetic classification as the unit roots. -/
theorem five_tests_iff {a E : ℕ} (odd : Odd a) (he : 0<E) :
    PrimeTests a 2 1 E ↔ Admissible a := by
  constructor
  · intro tests
    obtain ⟨w,val,loc⟩ := (cofinal_index_map_iff _ (index_grows a) Nat.Prime (by decide : 0<1) he _).mp tests
    have hit : signed (2+w)=5 := by simpa only [Nat.cast_one,Nat.cast_ofNat,one_mul,
      lucas_fibonacci_sum_two] using val
    rcases five_fibre _ hit with right|left
    · have eq : w=0 := by omega
      exact (limit_zero_iff a).mp (eq ▸ loc)
    · have eq : w= -5 := by omega
      obtain ⟨p,big,pr,cl⟩ := loc 2 (by decide) 2
      have div : 2∣index a p := dvd_mul_of_dvd_left
        (even_iff_two_dvd.mp ((pr.odd_of_ne_two (by omega)).pow.add_odd odd)) _
      have ev : (index a p:ℤ) ≡ 0 [ZMOD (2:ℤ)] := Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast div)
      rw [eq] at cl
      exact False.elim ((by decide : ¬(-5:ℤ) ≡ 0 [ZMOD 2]) (cl.symm.trans ev))
  · exact fun h => tests_of_admissible h (by decide) he

/-- With positive constant, the signed sequence at these quintic indices
takes the prime value five exactly when the constant is an integer cube. -/
theorem five_bilateral_iff {a : ℕ} (pos : 0<a) :
    (∃ x : ℤ, signed (2+fibre a x)=5) ↔ ∃ u : ℤ, u^3=a := by
  constructor
  · rintro ⟨x,hx⟩
    rcases five_fibre _ hx with eq|eq
    · have zero : fibre a x=0 := by omega
      have q : 0<x^2+x+1 := by nlinarith [sq_nonneg (2*x+1)]
      have h := (mul_eq_zero.mp zero).resolve_right q.ne'
      exact ⟨-x,by linarith only [h]⟩
    · exact (misses_negative_five pos x (by omega)).elim
  · rintro ⟨u,hu⟩
    have eq : fibre a (-u)=0 := by unfold fibre; rw [show (-u)^3+(a:ℤ)=0 by linarith only [hu],zero_mul]
    exact ⟨-u,by rw [eq,add_zero];decide⟩

/-- The monic example (t³+19)(t²+t+1)+2 has a local prime-parameter hit
for five at every modulus, but no integer parameter anywhere on the orbit. -/
theorem five_quintic_false_positive :
    (∀ M : ℕ, 0<M → ∀ B : ℕ, ∃ p : ℕ, B<p ∧ p.Prime ∧
      lucasFibonacciSum (2+index 19 p) ≡ 5 [MOD M]) ∧
    ∀ x : ℤ, signed (2+fibre 19 x)≠5 := by
  have admissible : Admissible 19 := by
    refine ⟨Or.inl (by decide),?_⟩
    intro p pp div
    have nat : p∣19 := by exact_mod_cast div
    have eq := (Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 19)).mp nat
    simp [eq]
  constructor
  · intro M pos B
    obtain ⟨p,big,pr,hit⟩ := tests_of_admissible (r:=2) (d:=1) (E:=1) admissible
      (by decide) (by decide) M pos (by simp) B
    exact ⟨p,big,pr,Int.natCast_modEq_iff.mp (by simpa only [Hit,one_mul,lucas_fibonacci_sum_two] using hit)⟩
  · intro x hx
    obtain ⟨u,hu⟩ := (five_bilateral_iff (a:=19) (by decide)).mp ⟨x,hx⟩
    have test : ∀ z : ZMod 7, z^3≠19 := by decide +kernel
    apply test u
    exact_mod_cast congrArg (fun v : ℤ => (v:ZMod 7)) hu

/-- Arbitrarily large prime cubic constants yield distinct monic quintics
with the same prime impostor and no signed integral preimage. -/
theorem arbitrarily_large_quintic_examples (B : ℕ) :
    ∃ a : ℕ, B<a ∧ a.Prime ∧ (∀ E : ℕ, 0<E → PrimeTests a 2 1 E) ∧
      ∀ x : ℤ, signed (2+fibre a x)≠5 := by
  obtain ⟨a,big,pr,cls⟩ := Nat.forall_exists_prime_gt_and_zmodEq B (q:=9) (a:=1)
    (by decide) ⟨1,0,by norm_num⟩
  have adm : Admissible a := by
    refine ⟨Or.inl cls,?_⟩
    intro p pp div
    have eq := (Nat.prime_dvd_prime_iff_eq pp pr).mp (by exact_mod_cast div)
    subst p
    have nine : a ≡ 1 [MOD 9] := Int.natCast_modEq_iff.mp cls
    change a%9=1%9 at nine
    omega
  refine ⟨a,big,pr,fun _ he => tests_of_admissible adm (by decide) he,?_⟩
  intro x hit
  obtain ⟨u,hu⟩ := (five_bilateral_iff pr.pos).mp ⟨x,hit⟩
  have eq := congrArg Int.natAbs hu
  simp only [Int.natAbs_pow,Int.natAbs_natCast] at eq
  exact Nat.Prime.not_prime_pow (by decide : 2≤3) (eq ▸ pr)

#print axioms arbitrarily_large_quintic_examples
#print axioms five_tests_iff
#print axioms five_bilateral_iff
#print axioms five_quintic_false_positive
end Arxiv.«2211.10788».QuinticIndex
