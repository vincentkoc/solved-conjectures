import HosoyaProgressionRootCoordinates
import Mathlib.RingTheory.Polynomial.IntegralNormalization

/-! A monic integral model of the actual progression polynomial, with all its roots. -/
namespace Arxiv.«2211.10788».OddHosoyaAction
open Polynomial Erdos478 Erdos478.FrobeniusCounts
noncomputable section

def progressionModel (r n : ℕ) := (upperIndexPolynomial r n).integralNormalization

theorem progressionModel_degree (r n : ℕ) :
    (progressionModel r n).natDegree=n := by
  rw [progressionModel,natDegree_integralNormalization,upperIndexPolynomial_natDegree]

theorem progressionModel_monic (r : ℕ) {n : ℕ} (pos : 0<n) : (progressionModel r n).Monic := by
  apply monic_integralNormalization
  apply ne_zero_of_natDegree_gt
  rwa [upperIndexPolynomial_natDegree]

theorem progression_leading (r n : ℕ) : (upperIndexPolynomial r n).leadingCoeff=(lucasFibonacciSum r:ℤ) := by
  rw [leadingCoeff,upperIndexPolynomial_natDegree,upperIndexPolynomial_top_coeff]

theorem normalize_prime_count (r : ℕ) {n p : ℕ} (pos : 0<n) [Fact p.Prime]
    (good : ¬p∣lucasFibonacciSum r) :
    primeRoots (progressionModel r n) p=primeRoots (upperIndexPolynomial r n) p := by
  let F := upperIndexPolynomial r n
  let C := Int.castRingHom (ZMod p)
  let c := C F.leadingCoeff
  have nz : c≠0 := by simpa [c,F,C,progression_leading,ZMod.natCast_eq_zero_iff] using good
  have hdeg : 1≤F.natDegree := by rwa [upperIndexPolynomial_natDegree]
  have same (x : ZMod p) : (progressionModel r n).eval₂ C (c*x)=0 ↔ F.eval₂ C x=0 := by
    change F.integralNormalization.eval₂ C (C F.leadingCoeff*x)=0 ↔ _
    rw [integralNormalization_eval₂_leadingCoeff_mul hdeg,mul_eq_zero]
    exact or_iff_right (pow_ne_zero _ nz)
  let e : ZMod p ≃ ZMod p := Equiv.mulLeft₀ c nz
  exact (Nat.card_congr (e.subtypeEquiv (fun x => (same x).symm))).symm

namespace Layer
variable {K : Type*} [Field K] [Algebra ℚ K] {n : ℕ} [NeZero n] (L : Layer K n)
local instance : CharZero K := Algebra.charZero_of_charZero ℚ K

def integralNode (r : ℕ) (i : ZMod n) :=
  ((Int.castRingHom K) (upperIndexPolynomial r n).leadingCoeff)*L.progressionRoot r i

theorem integralNode_injective (r : ℕ) : Function.Injective (L.integralNode r) := by
  have nz : (upperIndexPolynomial r n).leadingCoeff≠0 :=
    leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by rw [upperIndexPolynomial_natDegree];exact NeZero.pos n))
  intro i j h
  exact L.progressionRoot_injective r (mul_left_cancel₀ ((Int.cast_ne_zero.mpr nz):((Int.castRingHom K) _)≠0) h)

theorem integralNode_zero (r : ℕ) (i : ZMod n) :
    ((progressionModel r n).map (Int.castRingHom K)).IsRoot (L.integralNode r i) := by
  have pos : 1≤(upperIndexPolynomial r n).natDegree := by rw [upperIndexPolynomial_natDegree];exact NeZero.pos n
  rw [IsRoot.def,eval_map,integralNode,progressionModel,integralNormalization_eval₂_leadingCoeff_mul pos,←eval_map,
    L.progression_root_zero,mul_zero]

def integralIndexedRoot (r : ℕ) (i : ZMod n) : rootType K (progressionModel r n) := by
  refine ⟨L.integralNode r i,?_⟩
  have maps : (algebraMap ℚ K).comp (Int.castRingHom ℚ)=Int.castRingHom K := Subsingleton.elim _ _
  rw [((progressionModel_monic r (NeZero.pos n)).map _).mem_rootSet,←eval_map_algebraMap,map_map,maps]
  exact L.integralNode_zero r i

theorem integralNodes_complete (r : ℕ) : Function.Bijective (L.integralIndexedRoot r) := by
  classical
  have inj : Function.Injective (L.integralIndexedRoot r) := fun _ _ h =>
    L.integralNode_injective r (congrArg Subtype.val h)
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨inj,le_antisymm (Fintype.card_le_of_injective _ inj) ?_⟩
  rw [←Nat.card_eq_fintype_card,←Nat.card_eq_fintype_card,Nat.card_zmod]
  exact (((progressionModel r n).map (Int.castRingHom ℚ)).ncard_rootSet_le K).trans
    (natDegree_map_le.trans (progressionModel_degree r n).le)

include L in
theorem progression_model_good (r : ℕ) :
    CollisionLaw.Good (progressionModel r n) ∧ ((progressionModel r n).map (Int.castRingHom K)).Splits := by
  classical
  let F := progressionModel r n
  let P := F.map (Int.castRingHom K)
  have mon : F.Monic := progressionModel_monic r (NeZero.pos n)
  have deg : F.natDegree=n := progressionModel_degree r n
  have pdeg : P.natDegree=n := (mon.natDegree_map _).trans deg
  let f (i : ZMod n) : {x // x ∈ P.roots.toFinset} :=
    ⟨L.integralNode r i,Multiset.mem_toFinset.mpr ((mem_roots (mon.map _).ne_zero).mpr (L.integralNode_zero r i))⟩
  have inj : Function.Injective f := fun _ _ h => L.integralNode_injective r (congrArg Subtype.val h)
  have lower : n≤P.roots.toFinset.card := by simpa using Fintype.card_le_of_injective f inj
  have sp : P.Splits := splits_iff_card_roots.mpr (le_antisymm (card_roots' P)
    (pdeg ▸ lower.trans (Multiset.toFinset_card_le _)))
  have positive : 0<F.natDegree := by rw [deg];exact NeZero.pos n
  have maps : (algebraMap ℚ K).comp (Int.castRingHom ℚ)=Int.castRingHom K := Subsingleton.elim _ _
  refine ⟨⟨mon,positive,?_⟩,sp⟩
  apply (card_rootSet_eq_natDegree_iff_of_splits (K:=K) (mon.map _).ne_zero (by rw [map_map,maps];exact sp)).mp
  rw [mon.natDegree_map,deg,←ZMod.card n]
  exact (Fintype.card_congr (Equiv.ofBijective _ (L.integralNodes_complete r))).symm

#print axioms normalize_prime_count
#print axioms progression_model_good
end Layer
end
end Arxiv.«2211.10788».OddHosoyaAction
