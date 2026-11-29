import HosoyaPrimePolynomialRoots
import HosoyaSignedFibreRecovery

/-! Recover one signed fibre that works simultaneously for every modulus.
Prime parameters become unit-root tests on one translated polynomial. -/
namespace Arxiv.«2211.10788».PrimeFibre
open Polynomial CongruenceClosure ProgressionClosure RootObstruction Finset
open scoped Classical
noncomputable section

theorem bilateral_period (M : ℕ) [NeZero M] (w : ℤ) :
    ∃ T : ℕ, 0 < T ∧ ∀ z : ℤ, z ≡ w [ZMOD T] → signed z ≡ signed w [ZMOD M] := by
  obtain ⟨T,tp,fw⟩ := signed_forward_period M w
  refine ⟨T,tp,?_⟩
  intro z eq
  obtain ⟨S,sp,fz⟩ := signed_forward_period M z
  let k : ℤ := (w-z).natAbs+1
  let v : ℤ := z+(S:ℤ)*T*k
  have kp : 0 ≤ k := by dsimp [k];positivity
  have a : (1:ℤ) ≤ (S:ℤ)*T := by exact_mod_cast (Nat.mul_pos sp tp)
  have b := mul_le_mul_of_nonneg_right a kp
  have diff : w-z ≤ k := by dsimp [k];omega
  have wz : w ≤ v := by dsimp [v];linarith
  have zz : z ≤ v := by dsimp [v];linarith
  have zs : v ≡ z [ZMOD S] := Int.modEq_iff_dvd.mpr ⟨-(T:ℤ)*k,by dsimp [v];ring⟩
  have zt : v ≡ z [ZMOD T] := Int.modEq_iff_dvd.mpr ⟨-(S:ℤ)*k,by dsimp [v];ring⟩
  exact (ZMod.intCast_eq_intCast_iff ..).mp ((fz v zz zs).symm.trans (fw v wz (zt.trans eq)))

theorem subtract_target (P : ℤ[X]) (x w : ℤ) (m : ℕ) :
    (m:ℤ) ∣ (P-C w).eval x ↔ P.eval x ≡ w [ZMOD m] := by
  rw [eval_sub,eval_C,Int.modEq_iff_dvd]
  exact dvd_sub_comm

def primeTests (P : ℤ[X]) (r d E : ℕ) (y : ℤ) : Prop :=
  ∀ m : ℕ, 0 < m → m.Coprime E → ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧
    signed ((r:ℤ)+d*P.eval (p:ℤ)) ≡ y [ZMOD m]

def signedFibres (r d : ℕ) (y : ℤ) : Finset ℤ :=
  (Icc (-(↑(y.natAbs+r+2:ℕ):ℤ)) ((y.natAbs+r+2:ℕ):ℤ)).filter
    (fun w => signed ((r:ℤ)+d*w)=y)

theorem prime_tests_iff_fibre (P : ℤ[X]) (r : ℕ) {d E : ℕ} (hd : 0 < d) (he : 0 < E) (y : ℤ) :
    primeTests P r d E y ↔ ∃ w ∈ signedFibres r d y, PrimeIntersective (P-C w) := by
  constructor
  · intro tests
    by_contra! fail
    let S := signedFibres r d y
    have obstruct (j : S) : ∃ m : ℕ, 0 < m ∧ ¬UnitRoot (P-C j.val) m := by
      by_contra! all
      exact fail j.val j.prop all
    choose m pos missing using obstruct
    let D := ∏ j : S, m j
    have dp : 0 < D := prod_pos (fun j _ => pos j)
    obtain ⟨e,_,cop⟩ := exists_coprime_detector (d*D) y he
    have mp : 0 < detector (d*D) y e := Nat.mul_pos
      (Nat.zero_lt_of_lt (layer_size (Nat.mul_pos hd dp) y _))
      (Nat.zero_lt_of_lt (layer_size (Nat.mul_pos hd dp) y _))
    obtain ⟨p,big,pr,hit⟩ := tests _ mp cop D
    obtain ⟨w,cl,val,small⟩ := recover_signed_parameter hd dp r e y (P.eval (p:ℤ)) hit
    have mem : w ∈ S := Finset.mem_filter.mpr ⟨mem_Icc.mpr (by omega),val⟩
    let j : S := ⟨w,mem⟩
    have dv : m j ∣ D := dvd_prod_of_mem m (mem_univ j)
    have pm : m j < p := lt_of_le_of_lt (Nat.le_of_dvd dp dv) big
    have cp := pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (pos j) pm)
    exact missing j ⟨p,cp.isCoprime,(subtract_target P _ _ _).mpr (cl.of_dvd (by exact_mod_cast dv))⟩
  · rintro ⟨w,mem,inter⟩ M mp _ B
    let : NeZero M := ⟨mp.ne'⟩
    obtain ⟨T,tp,per⟩ := bilateral_period M ((r:ℤ)+d*w)
    obtain ⟨p,big,pr,eq⟩ := (cofinal_prime_roots _).mp inter T tp B
    refine ⟨p,big,pr,?_⟩
    rw [← (Finset.mem_filter.mp mem).2]
    exact per _ ((((subtract_target P _ w T).mp eq).mul_left (d:ℤ)).add_left r)

#print axioms bilateral_period
#print axioms prime_tests_iff_fibre
end
end Arxiv.«2211.10788».PrimeFibre
