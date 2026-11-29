import HosoyaOddTorusCoordinates
import HosoyaQuinticTraceRoots

/-! Trace coordinates index every root in each model. -/
namespace Arxiv.«2211.10788».OddHosoyaAction.Layer
open Polynomial QuinticTests DicksonModels DicksonDivisors PrimaryObstructions Erdos478.FrobeniusCounts HosoyaRadicalClasses
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K] {n : ℕ} [NeZero n] (L : Layer K n)
local instance : CharZero K := Algebra.charZero_of_charZero ℚ K

private theorem scaled {K : Type*} [Field K] (a x : K) (n : ℕ) :
    (dickson 1 (a^2) n).eval (a*x)=a^n*D n x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [D,dickson_zero]
  | one => simp [D,dickson_one]
  | more n h₀ h₁ =>
    change (dickson 1 (a^2) (n+2)).eval (a*x)=a^(n+2)*(dickson 1 1 (n+2)).eval x
    rw [dickson_add_two,dickson_add_two]
    simp only [eval_sub,eval_mul,eval_X,eval_C,h₀,h₁,D]
    ring

private theorem model_eval {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 0<n)
    (b : Bool) {x : K} (hx : D n x=level b) :
    (model K n b).IsRoot (Data.scale b*x) := by
  cases b with
  | false => simpa [model,Data.scale,IsRoot.def,D,level] using sub_eq_zero.mpr hx
  | true =>
    change (dickson 1 (121:K) n-C (27*11^(n-1))).eval (11*x)=0
    rw [eval_sub,eval_C,show (121:K)=11^2 by norm_num,scaled,hx]
    rw [show (11:K)^n=11^(n-1)*11 by rw [←pow_succ,Nat.sub_add_cancel hn]]
    norm_num [level]
    ring


def node (b : Bool) (i : ZMod n) := Data.scale b*traceValue (L.lift b*L.phase i)

theorem node_injective (b : Bool) : Function.Injective (L.node b) := by
  intro i j eq
  have nz : Data.scale (K:=K) b ≠ 0 := by cases b <;> norm_num [Data.scale]
  have tr := mul_left_cancel₀ nz eq
  rcases (trace_eq (mul_ne_zero (L.lift_ne b) (L.phase_ne i))
    (mul_ne_zero (L.lift_ne b) (L.phase_ne j))).mp tr with e|e
  · exact L.phase_injective (mul_left_cancel₀ (L.lift_ne b) e)
  · have contra := congrArg (·^n) e
    simp only [mul_pow,inv_pow,L.phase_pow,mul_one] at contra
    exact (L.asymmetric b contra).elim

theorem node_root (b : Bool) (i : ZMod n) : (model K n b).IsRoot (L.node b i) := by
  apply model_eval (NeZero.pos n) b
  rw [eval_trace (mul_ne_zero (L.lift_ne b) (L.phase_ne i)),mul_pow,L.phase_pow,mul_one,L.lift_trace]

theorem root_mem (b : Bool) (x : K) :
    x ∈ ((model ℤ n b).map (Int.castRingHom ℚ)).rootSet K ↔ (model K n b).IsRoot x := by
  rw [model_map,(model_degree ℚ (NeZero.pos n) b).monic.mem_rootSet,IsRoot.def,
    ←eval_map_algebraMap,model_map]

def indexedRoot (b : Bool) (i : ZMod n) : rootType K (model ℤ n b) :=
  ⟨L.node b i,(root_mem b _).mpr (L.node_root b i)⟩

theorem roots_complete (b : Bool) : Function.Bijective (L.indexedRoot b) := by
  classical
  have inj : Function.Injective (L.indexedRoot b) := fun _ _ h =>
    L.node_injective b (congrArg Subtype.val h)
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨inj,le_antisymm (Fintype.card_le_of_injective _ inj) ?_⟩
  rw [←Nat.card_eq_fintype_card,←Nat.card_eq_fintype_card,Nat.card_zmod]
  exact (((model ℤ n b).map (Int.castRingHom ℚ)).ncard_rootSet_le K).trans
    (natDegree_map_le.trans (model_degree ℤ (NeZero.pos n) b).natDegree_eq.le)

theorem fixed_pos (b : Bool) (g : Aut K) :
    0 < fixed K (model ℤ n b) g ↔ ∃ i, g (L.node b i)=L.node b i := by
  change 0 < Nat.card (MulAction.fixedBy (rootType K (model ℤ n b)) g) ↔ _
  rw [Nat.card_pos_iff]
  constructor
  · rintro ⟨⟨⟨v,hv⟩⟩,_⟩
    obtain ⟨i,rfl⟩ := (L.roots_complete b).2 v
    exact ⟨i,congrArg Subtype.val (MulAction.mem_fixedBy.mp hv)⟩
  · rintro ⟨i,hi⟩
    exact ⟨⟨⟨L.indexedRoot b i,MulAction.mem_fixedBy.mpr (Subtype.ext hi)⟩⟩,inferInstance⟩


#print axioms roots_complete
#print axioms fixed_pos

end
end Arxiv.«2211.10788».OddHosoyaAction.Layer
