import HosoyaProgressionRootCoordinates

/-! One affine motion controls the roots at every index offset. -/
namespace Arxiv.«2211.10788».OddHosoyaAction
open HosoyaRadicalClasses QuinticTests Erdos478.FrobeniusCounts
noncomputable section

def Motion.offsetIndex {n : ℕ} (M : Motion n) (r : ℕ) (i : ZMod n) :=
  (r:ZMod n)*M.source-M.target+M.slope.val*i

namespace Layer
variable {K : Type*} [Field K] [Algebra ℚ K] {n : ℕ} [NeZero n] (L : Layer K n)
local instance : CharZero K := Algebra.charZero_of_charZero ℚ K

theorem phase_nat_multiple (r : ℕ) (i : ZMod n) :
    L.phase ((r:ZMod n)*i)=L.phase i^r := by
  induction r with
  | zero => simp [phase]
  | succ r ih => rw [Nat.cast_succ,add_mul,one_mul,L.phase_add,ih,pow_succ]

private theorem phase_offset (M : Motion n) (r : ℕ) (i : ZMod n) :
    L.phase (M.offsetIndex r i)=L.phase M.source^r / L.phase M.target * L.phase (M.slope.val*i) := by
  simp only [Motion.offsetIndex,sub_eq_add_neg,L.phase_add,L.phase_nat_multiple,L.phase_neg,div_eq_mul_inv]

omit [NeZero n] in
private theorem phase_map (g : Aut K) (m : (ZMod n)ˣ) (hm : L.phase m.val=g L.z) (i : ZMod n) :
    g (L.phase i)=L.phase (m.val*i) := by rw [L.phase_mul,hm,phase,map_pow]

omit [Algebra ℚ K] in
private theorem inverse_chart {a b w : K} (nz : w≠0) (nw : w≠1) :
    (b-w⁻¹*a)/(w⁻¹-1)=(a-w*b)/(w-1) := by
  have nd := sub_ne_zero.mpr nw
  have ni : w⁻¹-1≠0 := sub_ne_zero.mpr (by simpa using nw)
  field_simp
  ring

theorem progression_root_action (g : Aut K) (r : ℕ) (i : ZMod n) :
    g (L.progressionRoot r i)=L.progressionRoot r ((L.action g).offsetIndex r i) := by
  have square : (g L.disc)^2=L.disc^2 := by rw [←map_pow,L.disc_sq,_root_.map_ofNat]
  have formula : L.disc=2*L.goldenRoot-1 := by simp [disc,goldenRoot,_root_.map_ofNat]
  obtain ⟨m,hm⟩ := L.exponent g
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp square with same|flip
  · have golden : g L.goldenRoot=L.goldenRoot := by
      rw [formula,map_sub,map_mul,_root_.map_ofNat,map_one] at same
      linear_combination same/2
    have con : g L.conjugateRoot=L.conjugateRoot := by simp [conjugateRoot,golden]
    have fw (b : Bool) : (g (L.lift b))^n=(L.lift b)^n := by
      rw [←map_pow,L.power,L.map_ratio]
      cases b <;> simp [torusValue,same,_root_.map_ofNat]
    choose d hd using fun b => L.translate (L.lift_ne b) (fw b)
    let M : Motion n := ⟨m,d false,d true⟩
    have acts : L.realizes g M := by
      intro b j
      cases b <;> exact L.forward_node hm (hd _) _
    rw [L.realize_unique (L.action_spec g) acts]
    have phaseEq : g (L.progressionPhase r i)=L.progressionPhase r (M.offsetIndex r i) := by
      simp only [progressionPhase,map_mul,map_inv₀,map_pow,hd,L.phase_map g m hm,L.phase_offset,M,mul_pow,
        div_eq_mul_inv,mul_inv_rev]
      ring
    simp only [progressionRoot,map_div₀,map_sub,map_mul,map_one,golden,con,phaseEq]
  · have golden : g L.goldenRoot=L.conjugateRoot := by
      rw [formula,map_sub,map_mul,_root_.map_ofNat,map_one] at flip
      unfold conjugateRoot
      linear_combination flip/2
    have con : g L.conjugateRoot=L.goldenRoot := by simp [conjugateRoot,golden]
    have rv (b : Bool) : ((g (L.lift b))⁻¹)^n=(L.lift b)^n := by
      have rev : (g (L.lift b))^n=((L.lift b)^n)⁻¹ := by
        rw [←map_pow,L.power,L.map_ratio,inv_eq_of_mul_eq_one_right (torus_pair L.disc_sq b).2]
        cases b <;> simp [torusValue,flip,_root_.map_ofNat]
      rw [inv_pow,rev,inv_inv]
    choose d hd using fun b => L.translate (L.lift_ne b) (rv b)
    let M : Motion n := ⟨-m,d false,d true⟩
    have acts : L.realizes g M := by
      intro b j
      cases b <;> simpa only [M,Motion.apply,Bool.false_eq_true,if_false,if_true,Units.val_neg,neg_mul,sub_eq_add_neg] using L.reverse_node hm (hd _) j
    rw [L.realize_unique (L.action_spec g) acts]
    have hh (b : Bool) : g (L.lift b)=(L.lift b*L.phase (d b))⁻¹ := by
      simpa using congrArg (·⁻¹) (hd b)
    have phaseEq : g (L.progressionPhase r i)=(L.progressionPhase r (M.offsetIndex r i))⁻¹ := by
      simp only [progressionPhase,map_mul,map_inv₀,map_pow,hh,L.phase_map g m hm,L.phase_offset,M,Units.val_neg,
        neg_mul,L.phase_neg,div_eq_mul_inv,mul_inv_rev,inv_inv,mul_pow,inv_pow]
      ring
    let w := L.progressionPhase r (M.offsetIndex r i)
    have nz : w≠0 := mul_ne_zero (div_ne_zero (pow_ne_zero _ (L.lift_ne false)) (L.lift_ne true)) (L.phase_ne _)
    simp only [progressionRoot,map_div₀,map_sub,map_mul,map_one,golden,con,phaseEq]
    exact inverse_chart nz (L.progressionPhase_ne_one _ _)

#print axioms progression_root_action
end Layer
end
end Arxiv.«2211.10788».OddHosoyaAction
