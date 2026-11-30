import HosoyaOddCyclotomicCharacters

/-! At odd levels divisible by five, the affine slope detects cyclotomic splitting. -/
namespace Arxiv.«2211.10788».OddIndexReaders
open OddHosoyaAction Erdos478.FrobeniusCounts
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K] {n : ℕ} [NeZero n] (L : Layer K n)
local instance : CharZero K := Algebra.charZero_of_charZero ℚ K
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

omit [NeZero n] in
private theorem phase_one : L.phase 1=L.z := by
  change L.z^(1:ZMod n).val=L.z
  rw [ZMod.val_one_eq_one_mod,←pow_eq_pow_mod 1 L.primitive.pow_eq_one,pow_one]

theorem fixes_phase_iff (h5 : 5∣n) (g : Aut K) :
    g L.z=L.z ↔ (L.action g).slope=1 := by
  constructor
  · intro fix
    have ex : L.phase (1:(ZMod n)ˣ).val=g L.z := (phase_one L).trans fix.symm
    have disc := L.disc_character h5 ex
    exact L.slope_fixed ex (by simpa [Layer.cycloChar,unitAt] using disc)
  · intro slope
    obtain ⟨u,ex⟩ := L.exponent g
    have alt := L.slope_alternative ex
    rw [slope] at alt
    have character : Layer.cycloChar h5 u=1 := by
      rcases alt with e|e
      · rw [←e];simp [Layer.cycloChar,unitAt]
      · have un : u= -1 := by simpa using (congrArg Neg.neg e).symm
        rw [un,Layer.cycloChar,unitAt_neg,Units.val_neg]
        simpa only [unitAt,map_one,Units.val_one] using QuadraticPeriod.char5_neg_one
    have same := L.slope_fixed ex (by simpa [character] using L.disc_character h5 ex)
    rw [slope] at same
    rw [←ex,←same]
    exact phase_one L

omit [NeZero n] in
theorem translation_fixed_iff {q : ℕ} [NeZero q] (h : q∣n) (M : Motion n) (s : M.slope=1) :
    (M.reduce h).fixedCount false=q ↔ (ZMod.castHom h (ZMod q)) M.source=0 := by
  let x := (ZMod.castHom h (ZMod q)) M.source
  have apply (j : ZMod q) : (M.reduce h).apply false j=x+j := by
    simp [Motion.reduce,Motion.apply,s,x]
  change _ ↔ x=0
  by_cases z : x=0
  · simp [Motion.fixedCount,apply,z]
  · have no (j : ZMod q) : x+j≠j := fun he => z (add_right_cancel (show x+j=0+j by simpa using he))
    simp [Motion.fixedCount,apply,no,z,(NeZero.ne q).symm]

#print axioms fixes_phase_iff
#print axioms translation_fixed_iff
end
end Arxiv.«2211.10788».OddIndexReaders
