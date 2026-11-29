import HosoyaFifthTowerFields
import HosoyaFifthTowerTraceCounts
import HosoyaFifthTowerFirstFailure

/-! The fixed-point observable for a first loss at level 5^(e+1). -/
namespace Arxiv.«2211.10788».FifthTower
open Polynomial Finset Erdos478 Erdos478.FrobeniusCounts DicksonModels PrimaryObstructions
open scoped Classical
noncomputable section

inductive Test | cyclo | source | target | previous deriving DecidableEq

instance : Fintype Test := Fintype.ofList [.cyclo,.source,.target,.previous] (by intro x; cases x <;> decide)

def form (R : Type*) [CommRing R] (e : ℕ) : Test → R[X]
  | .cyclo => cyclotomic (modulus e) R
  | .source => model R (modulus e) false
  | .target => model R (modulus e) true
  | .previous => model R (5^e) true

def weight (v : Test → ℕ) : ℝ :=
  if 0<v .cyclo ∧ 0<v .source ∧ v .target=0 ∧ 0<v .previous then 1 else 0

theorem good (e : ℕ) (i : Test) :
    CollisionLaw.Good (form ℤ e i) ∧ ((form ℤ e i).map (Int.castRingHom (FieldAt e))).Splits := by
  have md (n : ℕ) (hn : 0<n) (b : Bool) : CollisionLaw.Good (model ℤ n b) :=
    ⟨(model_degree ℤ hn b).monic,(model_degree ℤ hn b).natDegree_eq.symm ▸ hn,
      by rw [model_map]; exact model_separable hn b⟩
  cases i with
  | cyclo =>
    refine ⟨⟨cyclotomic.monic ..,?_,?_⟩,?_⟩
    · rw [form,natDegree_cyclotomic]; exact Nat.totient_pos.mpr (by positivity)
    · rw [form,map_cyclotomic]; exact separable_cyclotomic _ _
    · rw [form,map_cyclotomic]; exact field_splits e 0
  | source => exact ⟨md _ (by positivity) _,by rw [form,model_map]; exact field_splits e 5⟩
  | target => exact ⟨md _ (by positivity) _,by rw [form,model_map]; exact field_splits e 6⟩
  | previous => exact ⟨md _ (by positivity) _,by rw [form,model_map]; exact field_splits e 7⟩

private theorem prime_cyclo {p n : ℕ} [pr : Fact p.Prime] (hn : 0<n) (dv : n∣p-1) :
    0 < primeRoots (cyclotomic n ℤ) p := by
  obtain ⟨u,hu⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic (ZMod p)ˣ)
  have order : orderOf u=p-1 := by
    simpa only [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime pr.out] using hu
  obtain ⟨k,hk⟩ := dv
  have prim : IsPrimitiveRoot (u^k) n := (IsPrimitiveRoot.iff_orderOf.mpr order).pow
    (by have := pr.out.one_lt; omega) (hk.trans (Nat.mul_comm ..))
  change 0 < Nat.card (RootPairs.solutions (cyclotomic n ℤ) (ZMod p))
  apply Nat.card_pos_iff.mpr
  refine ⟨⟨⟨((u^k : (ZMod p)ˣ) : ZMod p),?_⟩⟩,inferInstance⟩
  rw [←eval_map,map_cyclotomic]
  exact (IsPrimitiveRoot.coe_units_iff.mpr prim).isRoot_cyclotomic hn

theorem prime_weight {p : ℕ} [pr : Fact p.Prime] (hp : 11<p) (e : ℕ) :
    (if firstFailure e p then (1:ℝ) else 0)=weight (fun i => primeRoots (form ℤ e i) p) := by
  let n := modulus e
  have src := model_roots (p:=p) (by positivity : 0<n) (by omega) false
  have tar := model_roots (p:=p) (by positivity : 0<n) (by omega) true
  have prev := model_roots (p:=p) (by positivity : 0<5^e) (by omega) true
  simp only [Bool.false_eq_true,if_false,if_true] at src tar prev
  unfold weight
  congr 1
  apply propext
  change firstFailure e p ↔ 0<primeRoots _ p ∧ 0<primeRoots (model ℤ n false) p ∧
    primeRoots (model ℤ n true) p=0 ∧ 0<primeRoots (model ℤ (5^e) true) p
  rw [src,show primeRoots (model ℤ n true) p=0 ↔ ¬0<primeRoots (model ℤ n true) p by omega,tar,prev]
  exact ⟨fun h => ⟨prime_cyclo (by positivity) (first_failure_splits hp h),h.1.1,h.1.2,h.2⟩,
    fun ⟨_,s,t,old⟩ => ⟨⟨s,t⟩,old⟩⟩

namespace Layer
variable {e : ℕ} {K : Type*} [Field K] [NumberField K] (L : Layer K e)

theorem fixed_cyclo (g : Aut K) :
    0 < fixed K (cyclotomic (modulus e) ℤ) g ↔ g L.z=L.z := by
  let n := modulus e
  have pos : 0<n := by positivity
  have mem (x : K) : x∈((cyclotomic n ℤ).map (Int.castRingHom ℚ)).rootSet K ↔ IsPrimitiveRoot x n := by
    rw [map_cyclotomic,(cyclotomic.monic n ℚ).mem_rootSet,←eval_map_algebraMap,map_cyclotomic]
    exact isRoot_cyclotomic_iff
  change 0 < Nat.card (MulAction.fixedBy (rootType K (cyclotomic n ℤ)) g) ↔ _
  rw [Nat.card_pos_iff]
  constructor
  · rintro ⟨⟨⟨x,fix⟩⟩,_⟩
    have eq : g x.val=x.val := congrArg Subtype.val (MulAction.mem_fixedBy.mp fix)
    obtain ⟨k,_,hk⟩ := ((mem x.val).mp x.prop).eq_pow_of_pow_eq_one L.primitive.pow_eq_one
    rw [←hk,map_pow,eq]
  · intro eq
    let x : rootType K (cyclotomic n ℤ) := ⟨L.z,(mem L.z).mpr L.primitive⟩
    exact ⟨⟨⟨x,MulAction.mem_fixedBy.mpr (Subtype.ext eq)⟩⟩,inferInstance⟩

theorem index_cyclo [IsGalois ℚ K] : L.cyclo.index=(modulus e).totient := by
  have hn : 0 < modulus e := by positivity
  have orbit : MulAction.orbit (Aut K) L.z = ↑(primitiveRoots (modulus e) K) := by
    ext x
    rw [Finset.mem_coe,mem_primitiveRoots hn]
    constructor
    · rintro ⟨g,rfl⟩
      exact L.primitive.map_of_injective (f:=g.toRingHom) g.injective
    · intro hx
      apply (Normal.minpoly_eq_iff_mem_orbit K).mp
      rw [←cyclotomic_eq_minpoly_rat hx hn,←cyclotomic_eq_minpoly_rat L.primitive hn]
  rw [Layer.cyclo,MulAction.index_stabilizer,orbit,Set.ncard_coe_finset,L.primitive.card_primitiveRoots]

end Layer
#print axioms good
#print axioms prime_weight
#print axioms Layer.fixed_cyclo
#print axioms Layer.index_cyclo
end
end Arxiv.«2211.10788».FifthTower
