import HosoyaQuinticTraceRoots

/-! The quintic trace action is affine. Outside the fifth cyclotomic stabilizer
each root set has a fixed point. Inside it, both actions are translations. -/
namespace Arxiv.«2211.10788».QuinticTests.Data
open Polynomial DicksonModels PrimaryObstructions Erdos478.FrobeniusCounts
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K] (r : Data K)
local instance : CharZero K := Algebra.charZero_of_charZero ℚ K

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem map_trace (g : Aut K) (x : K) : g (traceValue x)=traceValue (g x) := by
  simp [traceValue]

theorem phase_image (g : Aut K) : ∃ m : ZMod 5, r.phase m=g r.z :=
  r.phase_exists (by rw [←map_pow,r.primitive.pow_eq_one,map_one])

theorem lift_orientation (b : Bool) (g : Aut K) :
    (g (r.lift b))^5=(r.lift b)^5 ∨ (g (r.lift b))^5=((r.lift b)^5)⁻¹ := by
  apply (trace_eq (pow_ne_zero _ (fun h => r.lift_ne b (g.injective (h.trans (map_zero g).symm)))) (pow_ne_zero _ (r.lift_ne b))).mp
  rw [←map_pow,←map_trace,r.lift_trace]
  cases b <;> simp [level,_root_.map_ofNat]

theorem orientation_preserved (b : Bool) (g : Aut K) (h : g r.z=r.z ∨ g r.z=r.z⁻¹) :
    (g (r.lift b))^5=(r.lift b)^5 := by
  have eq : g (radicalFive r.z)=radicalFive r.z := by
    rcases h with h|h <;> simp [radicalFive,traceValue,h,add_comm,_root_.map_ofNat]
  rw [←map_pow,r.fifth]
  cases b <;> simp [torusValue,eq,_root_.map_ofNat]

omit [Algebra ℚ K] in
theorem translate {a v : K} (ha : a≠0) (hv : v^5=a^5) :
    ∃ d : ZMod 5, v=a*r.phase d := by
  obtain ⟨d,hd⟩ := r.phase_exists (x:=v/a) (by rw [div_pow,hv,div_self (pow_ne_zero _ ha)])
  exact ⟨d,by rw [hd]; field_simp⟩

private theorem map_node (g : Aut K) (b : Bool) (i : ZMod 5) :
    g (r.node b i)=scale b * traceValue (g (r.lift b)*g (r.phase i)) := by
  simp only [node,map_mul,map_trace]
  cases b <;> simp [scale,_root_.map_ofNat]

theorem forward_node {b : Bool} {g : Aut K} {m d : ZMod 5}
    (hm : r.phase m=g r.z) (hd : g (r.lift b)=r.lift b*r.phase d) (i : ZMod 5) :
    g (r.node b i)=r.node b (d+m*i) := by
  rw [r.map_node,hd]
  have move : g (r.phase i)=r.phase (m*i) := by rw [r.phase_mul,hm,phase,map_pow]
  rw [move,node,r.phase_add,mul_assoc]

theorem reverse_node {b : Bool} {g : Aut K} {m d : ZMod 5}
    (hm : r.phase m=g r.z) (hd : (g (r.lift b))⁻¹=r.lift b*r.phase d) (i : ZMod 5) :
    g (r.node b i)=r.node b (d-m*i) := by
  rw [r.map_node]
  have move : g (r.phase i)=r.phase (m*i) := by rw [r.phase_mul,hm,phase,map_pow]
  have flip (v : K) : traceValue v=traceValue v⁻¹ := by simp [traceValue,add_comm]
  rw [flip (g (r.lift b)*g (r.phase i)),mul_inv_rev,move,hd,node,sub_eq_add_neg,
    r.phase_add,r.phase_neg]
  congr 2
  ring

private theorem affine_fixed (m d : ZMod 5) (hm : m≠1) : ∃ i, d+m*i=i := by
  refine ⟨d/(1-m),?_⟩
  field_simp [sub_ne_zero.mpr hm.symm]
  ring

theorem fixed_outside (g : Aut K) (hz : g r.z≠r.z) (b : Bool) :
    0 < fixed K (model ℤ 5 b) g := by
  obtain ⟨m,hm⟩ := r.phase_image g
  obtain eq|eq := r.lift_orientation b g
  · obtain ⟨d,hd⟩ := r.translate (r.lift_ne b) eq
    have nm : m≠1 := fun e => hz (hm.symm.trans (e ▸ r.phase_one))
    obtain ⟨i,hi⟩ := affine_fixed m d nm
    exact (r.fixed_pos b g).mpr ⟨i,by rw [r.forward_node hm hd,hi]⟩
  · have nm : -m ≠ 1 := by
      intro e
      have e' : m = -1 := by linear_combination -e
      have hz' : g r.z=r.z⁻¹ := by rw [←hm,e',r.phase_neg,r.phase_one]
      exact r.asymmetric b ((r.orientation_preserved b g (Or.inr hz')).symm.trans eq)
    obtain ⟨d,hd⟩ := r.translate (r.lift_ne b) (by rw [inv_pow,eq,inv_inv])
    obtain ⟨i,hi⟩ := affine_fixed (-m) d nm
    exact (r.fixed_pos b g).mpr ⟨i,by rw [r.reverse_node hm hd,sub_eq_add_neg,←neg_mul,hi]⟩

def cyclo := MulAction.stabilizer (Aut K) r.z

theorem translation_exists (g : r.cyclo) (b : Bool) :
    ∃ d : ZMod 5, (g.val) (r.lift b)=r.lift b*r.phase d :=
  r.translate (r.lift_ne b) (r.orientation_preserved b g.val (Or.inl g.prop))

def shift (g : r.cyclo) (b : Bool) : ZMod 5 := (r.translation_exists g b).choose

theorem shift_spec (g : r.cyclo) (b : Bool) :
    (g.val) (r.lift b)=r.lift b*r.phase (r.shift g b) := (r.translation_exists g b).choose_spec

theorem fixed_inside (g : r.cyclo) (b : Bool) :
    0 < fixed K (model ℤ 5 b) g.val ↔ r.shift g b=0 := by
  rw [r.fixed_pos]
  have eq (i : ZMod 5) := r.forward_node (r.phase_one.trans g.prop.symm) (r.shift_spec g b) i
  simp only [one_mul] at eq
  constructor
  · rintro ⟨i,hi⟩
    have e := r.node_injective b ((eq i).symm.trans hi)
    exact add_right_cancel (e.trans (zero_add i).symm)
  · intro h
    exact ⟨0,by rw [eq,h,zero_add]⟩

#print axioms fixed_outside
#print axioms fixed_inside
end
end Arxiv.«2211.10788».QuinticTests.Data
