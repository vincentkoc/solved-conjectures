import HosoyaQuinticRadicals

/-! Parametrization of the five distinct roots by residues modulo five. -/
namespace Arxiv.«2211.10788».QuinticTests.Data
open Polynomial DicksonModels DicksonDivisors PrimaryObstructions Erdos478.FrobeniusCounts
noncomputable section
variable {K : Type*} [Field K] (r : Data K)

def phase (i : ZMod 5) := r.z^i.val

theorem phase_zero : r.phase 0=1 := by change r.z^0=1; rw [pow_zero]

theorem phase_one : r.phase 1=r.z := by change r.z^1=r.z; rw [pow_one]

theorem phase_fifth (i : ZMod 5) : r.phase i ^ 5=1 := by
  rw [phase,←pow_mul,Nat.mul_comm,pow_mul,r.primitive.pow_eq_one,one_pow]

theorem phase_ne (i : ZMod 5) : r.phase i ≠ 0 := pow_ne_zero _ (r.primitive.ne_zero (by decide))

theorem phase_add (i j : ZMod 5) : r.phase (i+j)=r.phase i*r.phase j := by
  simp only [phase,ZMod.val_add,←pow_add]
  simpa only [←r.primitive.eq_orderOf] using pow_mod_orderOf r.z (i.val+j.val)

theorem phase_neg (i : ZMod 5) : r.phase (-i)=(r.phase i)⁻¹ := by
  apply mul_right_cancel₀ (r.phase_ne i)
  rw [←r.phase_add,neg_add_cancel,r.phase_zero,inv_mul_cancel₀ (r.phase_ne i)]

theorem phase_mul (i j : ZMod 5) : r.phase (i*j)=(r.phase i)^j.val := by
  simp only [phase,ZMod.val_mul,←pow_mul]
  simpa only [←r.primitive.eq_orderOf] using pow_mod_orderOf r.z (i.val*j.val)

theorem phase_injective : Function.Injective r.phase := fun i j h =>
  ZMod.val_injective 5 (r.primitive.pow_inj (ZMod.val_lt i) (ZMod.val_lt j) h)

theorem phase_exists {x : K} (h : x^5=1) : ∃ i : ZMod 5, r.phase i=x := by
  obtain ⟨n,hn,eq⟩ := r.primitive.eq_pow_of_pow_eq_one h
  exact ⟨(n:ZMod 5),by simpa only [phase,ZMod.val_natCast_of_lt hn] using eq⟩

variable [CharZero K]

theorem lift_ne (b : Bool) : r.lift b ≠ 0 := by
  have pair := (torus_pair (radicalFive_sq r.primitive) b).2
  rw [←r.fifth] at pair
  rintro h
  simp [h] at pair

theorem lift_trace (b : Bool) : traceValue (r.lift b ^ 5)=level b := by
  have ⟨add,mul⟩ := torus_pair (radicalFive_sq r.primitive) b
  rw [r.fifth,traceValue,inv_eq_of_mul_eq_one_right mul]
  exact add

theorem asymmetric (b : Bool) : r.lift b ^ 5 ≠ (r.lift b ^ 5)⁻¹ := by
  let u := r.lift b ^ 5
  have nz : u ≠ 0 := pow_ne_zero _ (r.lift_ne b)
  have tr : u+u⁻¹=level b := r.lift_trace b
  intro eq
  have sq : u^2=1 := by change u=u⁻¹ at eq; rw [sq]; exact (congrArg (u*·) eq).trans (mul_inv_cancel₀ nz)
  rcases sq_eq_one_iff.mp sq with h|h <;> cases b <;> norm_num [h,level] at tr

def scale (b : Bool) : K := if b then 11 else 1

def node (b : Bool) (i : ZMod 5) : K := scale b * traceValue (r.lift b*r.phase i)

theorem node_injective (b : Bool) : Function.Injective (r.node b) := by
  intro i j eq
  have nz : scale (K:=K) b ≠ 0 := by cases b <;> norm_num [scale]
  have tr := mul_left_cancel₀ nz eq
  rcases (trace_eq (mul_ne_zero (r.lift_ne b) (r.phase_ne i))
    (mul_ne_zero (r.lift_ne b) (r.phase_ne j))).mp tr with e|e
  · exact r.phase_injective (mul_left_cancel₀ (r.lift_ne b) e)
  · have contra := congrArg (·^5) e
    simp only [mul_pow,inv_pow,r.phase_fifth,mul_one] at contra
    exact (r.asymmetric b contra).elim

theorem node_root (b : Bool) (i : ZMod 5) : (model K 5 b).IsRoot (r.node b i) := by
  let x := traceValue (r.lift b*r.phase i)
  have test : D 5 x=level b := by
    rw [show D 5 x=traceValue ((r.lift b*r.phase i)^5) from
      eval_trace (mul_ne_zero (r.lift_ne b) (r.phase_ne i)) 5,mul_pow,r.phase_fifth,mul_one,r.lift_trace]
  change (model K 5 b).eval (scale b*x)=0
  cases b <;> norm_num [model,scale,dickson_five,D,level,eval_ofNat] at test ⊢
  · linear_combination test
  · linear_combination 161051*test

variable [Algebra ℚ K]

omit [CharZero K] in
theorem root_mem (b : Bool) (x : K) :
    x ∈ ((model ℤ 5 b).map (Int.castRingHom ℚ)).rootSet K ↔ (model K 5 b).IsRoot x := by
  rw [model_map,(model_degree ℚ (by decide : 0<5) b).monic.mem_rootSet,IsRoot.def,
    ←eval_map_algebraMap,model_map]

def indexedRoot (b : Bool) (i : ZMod 5) : rootType K (model ℤ 5 b) :=
  ⟨r.node b i,(root_mem b _).mpr (r.node_root b i)⟩

theorem roots_complete (b : Bool) : Function.Bijective (r.indexedRoot b) := by
  classical
  have inj : Function.Injective (r.indexedRoot b) := fun _ _ h =>
    r.node_injective b (congrArg Subtype.val h)
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨inj,le_antisymm (Fintype.card_le_of_injective _ inj) ?_⟩
  rw [←Nat.card_eq_fintype_card,←Nat.card_eq_fintype_card,Nat.card_zmod]
  exact (((model ℤ 5 b).map (Int.castRingHom ℚ)).ncard_rootSet_le K).trans
    (natDegree_map_le.trans (model_degree ℤ (by decide : 0<5) b).natDegree_eq.le)

theorem fixed_pos (b : Bool) (g : Aut K) :
    0 < fixed K (model ℤ 5 b) g ↔ ∃ i, g (r.node b i)=r.node b i := by
  change 0 < Nat.card (MulAction.fixedBy (rootType K (model ℤ 5 b)) g) ↔ _
  rw [Nat.card_pos_iff]
  constructor
  · rintro ⟨⟨⟨v,hv⟩⟩,_⟩
    obtain ⟨i,rfl⟩ := (r.roots_complete b).2 v
    exact ⟨i,congrArg Subtype.val (MulAction.mem_fixedBy.mp hv)⟩
  · rintro ⟨i,hi⟩
    exact ⟨⟨⟨r.indexedRoot b i,MulAction.mem_fixedBy.mpr (Subtype.ext hi)⟩⟩,inferInstance⟩

#print axioms roots_complete
#print axioms fixed_pos
end
end Arxiv.«2211.10788».QuinticTests.Data
