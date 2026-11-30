import HosoyaOddQuadraticForms

/-! The odd-parameter quadratic obstruction as a single Frobenius character. -/
namespace Arxiv.«2211.10788».AlmostPrimeSupport
open Polynomial Erdos478 Erdos478.FrobeniusCounts OddHosoyaAction MulAction
open scoped Classical
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

def minusForm (R : Type*) [CommRing R] : R[X] := X^2-C (-11)

theorem minus_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (minusForm R).map f=minusForm S := by simp [minusForm,map_ofNat]

theorem minus_local (p : ℕ) [Fact p.Prime] :
    0<primeRoots (minusForm ℤ) p ↔ IsSquare (-11:ZMod p) := by
  change 0<Nat.card (RootPairs.solutions (minusForm ℤ) (ZMod p)) ↔ _
  rw [Nat.card_pos_iff]
  have root (x : ZMod p) : (minusForm ℤ).eval₂ (Int.castRingHom (ZMod p)) x=0 ↔ x^2= -11 := by
    rw [←eval_map,minus_map];simp only [minusForm,eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero]
  constructor
  · rintro ⟨⟨⟨x,h⟩⟩,_⟩
    exact ⟨x,by simpa only [pow_two] using ((root x).mp h).symm⟩
  · rintro ⟨x,h⟩
    exact ⟨⟨⟨x,(root x).mpr (by simpa only [pow_two] using h.symm)⟩⟩,inferInstance⟩

variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := Algebra.charZero_of_charZero ℚ K

theorem minus_good {n : ℕ} [NeZero n] (L : Layer K n) (h11 : 11∣n) :
    CollisionLaw.Good (minusForm ℤ) ∧ ((minusForm ℤ).map (Int.castRingHom K)).Splits := by
  let w := QuadraticPeriod.period 11 (L.atDivisor (Nat.div_mul_cancel h11)).z
  have sq : w^2= -11 := QuadraticPeriod.eleven_sq (L.atDivisor (Nat.div_mul_cancel h11)).primitive
  have mon : (minusForm ℤ).IsMonicOfDegree 2 := by
    exact ⟨by unfold minusForm; compute_degree!,monic_X_pow_sub_C _ (by decide : 2≠0)⟩
  refine ⟨⟨mon.monic,mon.natDegree_eq.symm ▸ (by decide : 0<2),?_⟩,?_⟩
  · rw [minus_map];exact separable_X_pow_sub_C (n:=2) _ (by norm_num) (by norm_num)
  · rw [minus_map,show minusForm K=(X-C w)*(X-C (-w)) by unfold minusForm;rw [←sq,map_pow,map_neg];ring]
    exact (Splits.X_sub_C _).mul (Splits.X_sub_C _)

theorem minus_fixed {n : ℕ} [NeZero n] (L : Layer K n) (h5 : 5∣n) (h11 : 11∣n) (g : Aut K) :
    (0<fixed K (minusForm ℤ) g) ↔ signProduct h5 h11 (L.action g)=1 := by
  let w := QuadraticPeriod.period 11 (L.atDivisor (Nat.div_mul_cancel h11)).z
  have sq : w^2= -11 := QuadraticPeriod.eleven_sq (L.atDivisor (Nat.div_mul_cancel h11)).primitive
  have nz : w≠0 := by intro e; rw [e] at sq; norm_num at sq
  have mono : (minusForm ℚ).Monic := monic_X_pow_sub_C _ (by decide : 2≠0)
  have mem (x : K) : x ∈ ((minusForm ℤ).map (Int.castRingHom ℚ)).rootSet K ↔ x=w ∨ x= -w := by
    rw [minus_map,mono.mem_rootSet]
    simp only [minusForm,map_sub,map_pow,aeval_X,map_neg,map_ofNat,sub_eq_zero,←sq,
      sq_eq_sq_iff_eq_or_eq_neg]
  have iff : 0<fixed K (minusForm ℤ) g ↔ g w=w := by
    change 0 < Nat.card (fixedBy (rootType K (minusForm ℤ)) g) ↔ _
    rw [Nat.card_pos_iff]
    constructor
    · rintro ⟨⟨⟨⟨x,hx⟩,hg⟩⟩,_⟩
      have gx := congrArg Subtype.val (mem_fixedBy.mp hg)
      change g x=x at gx
      rcases (mem x).mp hx with e|e <;> subst x
      · exact gx
      · simpa using gx
    · intro hw
      exact ⟨⟨⟨⟨w,(mem w).mpr (Or.inl rfl)⟩,mem_fixedBy.mpr (Subtype.ext hw)⟩⟩,inferInstance⟩
  rw [iff,L.eleven_character h5 h11 g]
  change ((signProduct h5 h11 (L.action g):ℤ):K)*w=w ↔ _
  rw [mul_eq_right₀ nz]
  norm_cast

#print axioms minus_local
#print axioms minus_good
#print axioms minus_fixed
end
end Arxiv.«2211.10788».AlmostPrimeSupport
