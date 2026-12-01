import HosoyaNormPrimeOffsetDepth

/-! The finite dyadic losses can be read from source, target and
progression polynomial root counts on the same Kummer layer. -/
namespace Arxiv.«2211.10788».NormEuler
open OddHosoyaAction HosoyaCoindexFibres
open scoped Classical
noncomputable section

theorem reduced_slope {d n : ℕ} [NeZero n] (dw : d∣n) (M : Motion n) :
    (M.reduce dw).slope=1 ↔ M.slope.val.val ≡ 1 [MOD d] := by
  rw [Units.ext_iff]
  change ZMod.castHom dw (ZMod d) M.slope.val=1 ↔ _
  rw [ZMod.castHom_apply,ZMod.cast_eq_val]
  simpa only [Nat.cast_one] using ZMod.natCast_eq_natCast_iff M.slope.val.val 1 d

theorem reduced_zero {d n : ℕ} [NeZero n] (dw : d∣n) (x : ZMod n) :
    ZMod.castHom dw (ZMod d) x=0 ↔ d∣x.val := by
  rw [ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.natCast_eq_zero_iff]

theorem reduced_full {d n : ℕ} [NeZero n] [NeZero d] (dw : d∣n) (M : Motion n) (b : Bool) :
    (M.reduce dw).fixedCount b=d ↔ M.slope.val.val ≡ 1 [MOD d] ∧
      d∣(if b then M.target else M.source).val := by
  have target (m : Motion d) : m.fixedCount true=d ↔ m.slope=1 ∧ m.target=0 :=
    full_source (⟨m.slope,m.target,0⟩ : Motion d)
  cases b
  · rw [full_source,reduced_slope];exact and_congr_right' (reduced_zero dw _)
  · rw [target,reduced_slope];exact and_congr_right' (reduced_zero dw _)

theorem reduced_bank {d n : ℕ} [NeZero n] [NeZero d] (dw : d∣n) (M : Motion n) :
    (∃ r : Fin d,(M.reduce dw).offsetFixed r.val=d) ↔
      M.slope.val.val ≡ 1 [MOD d] ∧ M.source.val.gcd d∣M.target.val := by
  simp_rw [offset_full,reduced_slope]
  rw [←modular_multiple,exists_and_left]
  congr! 2
  funext r
  change (_ * ZMod.castHom dw (ZMod d) M.source=ZMod.castHom dw (ZMod d) M.target) = _
  have e (x : ZMod n) : ZMod.castHom dw (ZMod d) x=(x.val:ZMod d) := by
    rw [ZMod.castHom_apply,ZMod.cast_eq_val]
  rw [e,e]

def firstRead (j : ℕ) (s t t' : ℕ) : ℝ :=
  if s=2^(j+1) ∧ t=2^j ∧ t'≠2^(j+1) then 1 else 0
def halfRead (j : ℕ) (t t' : ℕ) (a : Fin (2^(j+2)) → ℕ) : ℝ :=
  if (∃ r,a r=2^(j+2)) ∧ t=2^j ∧ t'≠2^(j+1) then 1 else 0

theorem first_read {n j : ℕ} [NeZero n] (M : Motion n) (d : 2^(j+1)∣n) :
    let l := (pow_dvd_pow 2 (by omega : j≤j+1)).trans d
    firstRead j ((M.reduce d).fixedCount false) ((M.reduce l).fixedCount true)
      ((M.reduce d).fixedCount true)=firstLoss j M := by
  dsimp only
  simp only [firstRead,ne_eq,reduced_full]
  simp only [if_true,firstLoss,Pi.sub_apply,cylinder,U,D,identityAxis,dividesAxis]
  have slope := fun (h : M.slope.val.val ≡ 1 [MOD 2^(j+1)]) => h.of_dvd (pow_dvd_pow 2 (by omega : j≤j+1))
  have y := fun (h : 2^(j+1)∣M.target.val) => (pow_dvd_pow 2 (by omega : j≤j+1)).trans h
  split_ifs <;> simp_all

theorem half_read {n j : ℕ} [NeZero n] (M : Motion n) (d : 2^(j+2)∣n) :
    let m := (pow_dvd_pow 2 (by omega : j+1≤j+2)).trans d
    let l := (pow_dvd_pow 2 (by omega : j≤j+2)).trans d
    halfRead j ((M.reduce l).fixedCount true) ((M.reduce m).fixedCount true)
      (fun r => (M.reduce d).offsetFixed r.val)=halfEvent j M := by
  dsimp only
  simp only [halfRead,ne_eq,reduced_bank,reduced_full]
  simp only [if_true,halfEvent,Pi.sub_apply,cylinder,U,D,identityAxis,dividesAxis,pow_zero,one_dvd,if_true,mul_one]
  have um := fun (h : M.slope.val.val ≡ 1 [MOD 2^(j+2)]) => h.of_dvd (pow_dvd_pow 2 (by omega : j+1≤j+2))
  have ul := fun (h : M.slope.val.val ≡ 1 [MOD 2^(j+2)]) => h.of_dvd (pow_dvd_pow 2 (by omega : j≤j+2))
  have yl := fun (h : 2^(j+1)∣M.target.val) => (pow_dvd_pow 2 (by omega : j≤j+1)).trans h
  by_cases u : M.slope.val.val ≡ 1 [MOD 2^(j+2)]
  · by_cases y : 2^j∣M.target.val
    · by_cases z : 2^(j+1)∣M.target.val
      · simp [u,um u,ul u,y,z]
      · simp only [dyadic_gcd (by omega : j<j+2) y z]
        by_cases x : 2^(j+1)∣M.source.val <;> simp [u,um u,ul u,y,z,x]
    · have z := mt yl y
      simp [u,ul u,y,z]
  · simp [u]

#print axioms first_read
#print axioms half_read
end
end Arxiv.«2211.10788».NormEuler
