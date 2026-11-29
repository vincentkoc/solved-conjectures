import HosoyaSparseAffineExceptions

/-! Preserve all selected prime valuations on an entire affine parameter progression. -/
namespace Arxiv.«2211.10788».HosoyaAffineAlgebra
open Finset HosoyaSquareClasses QuadraticAlgebra

private theorem value_sum (n : ℕ) :
    HosoyaNeighbor.upper.value n+HosoyaNeighbor.lower.value n=7*Nat.fib (n+2) := by
  simp only [HosoyaNeighbor.value,lowerNeighborAtAddTwo,lucasFibonacciSum,Nat.fib_add_two];omega

theorem simultaneous_period (M : ℕ) [NeZero M] :
    ∃ E : ℕ,0<E ∧ ∀ (u : AffineSite) (t j : ℕ), u.value (t+E*j) ≡ u.value t [MOD M] := by
  let : Finite (FibAlg (ZMod M)) := Finite.of_equiv _ (QuadraticAlgebra.equivProd (1:ZMod M) 1).symm
  let X := rootUnit (ZMod M)
  let E := orderOf X
  have root : (ω:FibAlg (ZMod M))^E=1 := by
    change X.val^orderOf X=1
    simpa only [Units.val_pow_eq_pow_val,Units.val_one] using congrArg Units.val (pow_orderOf_eq_one X)
  refine ⟨E,orderOf_pos X,?_⟩
  rintro ⟨s,r,d⟩ t j
  let n := r+d*t
  let l := r+d*(t+E*j)
  have eq : (ω:FibAlg (ZMod M))^(l+2)=ω^(n+2) := by
    rw [show l+2=n+2+E*(d*j) by dsimp [l,n];ring,pow_add,pow_mul,root,one_pow,mul_one]
  have forms := eq
  rw [upper_power,upper_power] at forms
  have fib : (Nat.fib (l+2) : ZMod M)=Nat.fib (n+2) := by
    simpa using congrArg QuadraticAlgebra.im forms
  have upper : (lucasFibonacciSum (l+2) : ZMod M)=lucasFibonacciSum (n+2) := by
    have re := congrArg QuadraticAlgebra.re forms
    simp [fib] at re
    exact re
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  cases s
  · exact upper
  · have el := congrArg (fun x : ℕ => (x:ZMod M)) (value_sum l)
    have en := congrArg (fun x : ℕ => (x:ZMod M)) (value_sum n)
    push_cast at el en
    change (HosoyaNeighbor.lower.value l : ZMod M)=HosoyaNeighbor.lower.value n
    change (HosoyaNeighbor.upper.value l : ZMod M)=HosoyaNeighbor.upper.value n at upper
    linear_combination el-en-upper+7*fib

private theorem exact_val {p x y : ℕ} (pr : p.Prime) (hx : x≠0) (hy : y≠0)
    (cong : y ≡ x [MOD p^(x.factorization p+1)]) : y.factorization p=x.factorization p := by
  let e := x.factorization p
  have low : p^e∣y := by
    apply (((cong.of_dvd (pow_dvd_pow p (Nat.le_succ e))).dvd_iff (dvd_refl _)).mpr)
    exact (pr.pow_dvd_iff_le_factorization hx).mpr le_rfl
  have high : ¬p^(e+1)∣y := by
    intro h
    exact Nat.pow_succ_factorization_not_dvd hx pr ((cong.dvd_iff (dvd_refl _)).mp h)
  rw [pr.pow_dvd_iff_le_factorization hy] at low high
  change y.factorization p=e
  omega

theorem freeze_valuations (T : Finset AffineSite) (S : Finset ℕ)
    (prime : ∀ p∈S,p.Prime) (t : ℕ) :
    ∃ E : ℕ,0<E ∧ ∀ j,∀ u∈T,∀ p∈S,(u.value (t+E*j)).factorization p=(u.value t).factorization p := by
  let M := ∏ u∈T, ∏ p∈S,p^((u.value t).factorization p+1)
  let : NeZero M := ⟨(prod_pos (fun u _ => prod_pos fun p hp => pow_pos (prime p hp).pos _)).ne'⟩
  obtain ⟨E,he,cong⟩ := simultaneous_period M
  refine ⟨E,he,fun j u hu p hp => exact_val (prime p hp) (pos_value _ _).ne' (pos_value _ _).ne' ?_⟩
  have inner := dvd_prod_of_mem (fun p : ℕ => p^((u.value t).factorization p+1)) hp
  have outer := dvd_prod_of_mem (fun u : AffineSite => ∏ p∈S,p^((u.value t).factorization p+1)) hu
  exact (cong u t j).of_dvd (inner.trans outer)

#print axioms freeze_valuations
end Arxiv.«2211.10788».HosoyaAffineAlgebra
