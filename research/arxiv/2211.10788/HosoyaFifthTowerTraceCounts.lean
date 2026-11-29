import HosoyaFifthTowerRadicals

/-! Count fixed Dickson roots at the top and the preceding fifth-power level
by divisibility of the corresponding translation. -/
namespace Arxiv.«2211.10788».FifthTower
open Polynomial QuinticTests DicksonDivisors DicksonModels PrimaryObstructions Erdos478.FrobeniusCounts
noncomputable section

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

namespace Layer
variable {K : Type*} [Field K] [NumberField K] {e : ℕ} (L : Layer K e)

private theorem top_asymmetric (b : Bool) : L.lift b^modulus e≠(L.lift b^modulus e)⁻¹ := by
  have h := L.first.asymmetric b
  change (L.lift b^(5^e))^5≠_ at h
  simpa only [first,←pow_mul,←pow_succ] using h

private theorem top_trace (b : Bool) : traceValue (L.lift b^modulus e)=level b := by
  have h := L.first.lift_trace b
  simpa only [first,←pow_mul,←pow_succ] using h

private theorem top_ne (b : Bool) : L.lift b≠0 := by
  intro h
  exact L.first.lift_ne b (by change L.lift b^(5^e)=0; rw [h,zero_pow (by positivity : 5^e≠0)])

private theorem root_mem {n : ℕ} (hn : 0<n) (b : Bool) (x : K) :
    x ∈ ((model ℤ n b).map (Int.castRingHom ℚ)).rootSet K ↔ (model K n b).IsRoot x := by
  rw [model_map,(model_degree ℚ hn b).monic.mem_rootSet,IsRoot.def,←eval_map_algebraMap,model_map]

/-- On the subgroup fixing the depth-e root of unity, a trace root at any
divisor degree n exists exactly when n divides the radical shift. -/
theorem fixed_divisor_iff {n m : ℕ} (hn : 0<n) (hm : m*n=modulus e)
    (g : L.cyclo) (b : Bool) : 0 < fixed K (model ℤ n b) g.val ↔ n ∣ (L.shift g b).val := by
  classical
  let w := L.z^m
  let a := L.lift b^m
  have wn : IsPrimitiveRoot w n := L.primitive.pow (by positivity) hm.symm
  have wz := wn.ne_zero hn.ne'
  have az : a≠0 := pow_ne_zero m (L.top_ne b)
  let v (i : Fin n) := a*w^i.val
  let node (i : Fin n) := Data.scale b*traceValue (v i)
  have vn (i : Fin n) : v i≠0 := mul_ne_zero az (pow_ne_zero _ wz)
  have power_v (i : Fin n) : (v i)^n=L.lift b^modulus e := by
    dsimp only [v,a]
    rw [mul_pow,←pow_mul,hm,←pow_mul,Nat.mul_comm i.val n,pow_mul,wn.pow_eq_one,one_pow,mul_one]
  have scale_ne : Data.scale (K:=K) b≠0 := by cases b <;> norm_num [Data.scale]
  let root (i : Fin n) : rootType K (model ℤ n b) :=
    ⟨node i,(root_mem hn b _).mpr (model_eval hn b (by rw [eval_trace (vn i),power_v,L.top_trace]))⟩
  have inj : Function.Injective root := by
    intro i j eq
    have tr := mul_left_cancel₀ scale_ne (congrArg Subtype.val eq)
    rcases (trace_eq (vn i) (vn j)).mp tr with same|flip
    · exact Fin.ext (wn.pow_inj i.isLt j.isLt (mul_left_cancel₀ az same))
    · exact (L.top_asymmetric b (by simpa only [power_v,inv_pow] using congrArg (·^n) flip)).elim
  have sur : Function.Surjective root := by
    apply ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,?_⟩).2
    apply le_antisymm (Fintype.card_le_of_injective _ inj)
    rw [Fintype.card_fin,←Nat.card_eq_fintype_card]
    exact (((model ℤ n b).map (Int.castRingHom ℚ)).ncard_rootSet_le K).trans
      (natDegree_map_le.trans (model_degree ℤ hn b).natDegree_eq.le)
  have gw : g.val w=w := by change g.val (L.z^m)=_; rw [map_pow,show g.val L.z=L.z from g.prop]
  let d := (L.shift g b).val
  have move (i : Fin n) : g.val (v i)=v i*w^d := by
    simp only [v,a,map_mul,map_pow,gw,L.shift_spec,mul_pow,phase]
    dsimp only [w,d]
    rw [←pow_mul,Nat.mul_comm (L.shift g b).val m,pow_mul]
    ring
  have acts (i : Fin n) : g.val (node i)=Data.scale b*traceValue (v i*w^d) := by
    have sc : g.val (Data.scale b)=Data.scale b := by cases b <;> simp [Data.scale,_root_.map_ofNat]
    simp only [node,map_mul,sc,traceValue,map_add,map_inv₀,move]
  have fix (i : Fin n) : g.val (node i)=node i ↔ n∣d := by
    rw [acts,show node i=Data.scale b*traceValue (v i) from rfl,mul_right_inj' scale_ne,
      trace_eq (mul_ne_zero (vn i) (pow_ne_zero _ wz)) (vn i)]
    constructor
    · rintro (yes|no)
      · apply wn.dvd_of_pow_eq_one
        exact mul_left_cancel₀ (vn i) (yes.trans (mul_one _).symm)
      · have z : (w^d)^n=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul,wn.pow_eq_one,one_pow]
        exact (L.top_asymmetric b (by simpa only [mul_pow,z,mul_one,inv_pow,power_v] using congrArg (·^n) no)).elim
    · intro hd
      exact Or.inl (by rw [(wn.pow_eq_one_iff_dvd d).mpr hd,mul_one])
  change 0 < Nat.card (MulAction.fixedBy (rootType K (model ℤ n b)) g.val) ↔ _
  rw [Nat.card_pos_iff]
  constructor
  · rintro ⟨⟨⟨x,hx⟩⟩,_⟩
    obtain ⟨i,rfl⟩ := sur x
    exact (fix i).mp (congrArg Subtype.val (MulAction.mem_fixedBy.mp hx))
  · intro hd
    let i : Fin n := ⟨0,hn⟩
    exact ⟨⟨⟨root i,MulAction.mem_fixedBy.mpr (Subtype.ext ((fix i).mpr hd))⟩⟩,inferInstance⟩

#print axioms fixed_divisor_iff
end Layer
end
end Arxiv.«2211.10788».FifthTower
