import Green33RecoveryEntropy
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
/-! Two independent approximation parameters force vanishing information per label. -/
open Filter
open scoped Topology
namespace Green33LiftRecovery
theorem entropy_squeeze {ι : Type*} {l : Filter ι} (F B D E : ι → ℝ) (K r : ℕ) (one : 1≤K)
    (low : ∀ i,0≤F i) (bd : Tendsto B l (𝓝 0)) (cd : Tendsto D l (𝓝 0)) (er : Tendsto E l (𝓝 0))
    (cap : ∀ (q : ℕ+) (z : ℝ), 0<z → z≤1 →
      let t := (1/(q:ℝ))^r/4
      ∀ᶠ i in l, F i ≤ (1/(q:ℝ)+r*D i/t^2)*(Real.log K-Real.log z) +
        (B i+2*E i*(r+1)/t)*(-Real.log z)+Real.log (1+((K:ℝ)-1)*z)) :
    Tendsto F l (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun b hb => Eventually.of_forall fun i => hb.trans_le (low i),?_⟩
  intro ε ep
  have kg : (1:ℝ)≤K := by exact_mod_cast one
  let z : ℝ := min 1 (ε/(3*(K+1)))
  have zp : 0<z := by dsimp [z]; positivity
  have zu : z≤1 := min_le_left ..
  have zus : z≤ε/(3*(K+1)) := min_le_right ..
  have zs := (le_div_iff₀ (by positivity : (0:ℝ)<3*(K+1))).mp zus
  have small : Real.log (1+((K : ℝ)-1)*z) ≤ ε/3 := by
    have pos : 0<1+((K:ℝ)-1)*z := by positivity
    linarith [Real.log_le_sub_one_of_pos pos,show (0:ℝ)≤z*K by positivity]
  obtain ⟨n,hn⟩ := exists_nat_gt (3*(Real.log K-Real.log z)/ε)
  let q := Nat.succPNat n
  have qp : (0:ℝ)<(q:ℝ) := by exact_mod_cast q.property
  have nq : (n:ℝ)<q := by change (n:ℝ)<(n+1:ℕ); exact_mod_cast Nat.lt_succ_self n
  have smallq : 1/(q:ℝ)*(Real.log K-Real.log z)<ε/3 := by
    have s := (div_lt_iff₀ ep).mp (hn.trans nq)
    rw [one_div,←div_eq_inv_mul]
    apply (div_lt_iff₀ qp).mpr
    linarith
  let t := (1/(q:ℝ))^r/4
  let b := Real.log (1+((K:ℝ)-1)*z)
  have h := ((((tendsto_const_nhds (x:=1/(q:ℝ))).add ((cd.const_mul (r:ℝ)).div_const (t^2))).mul_const (Real.log K-Real.log z)).add
    ((bd.add (((er.const_mul 2).mul_const ((r:ℝ)+1)).div_const t)).mul_const (-Real.log z))).add_const b
  simp only [mul_zero,zero_div,zero_mul,add_zero] at h
  have near := h.eventually (gt_mem_nhds (show 1/(q:ℝ)*(Real.log K-Real.log z)+b<ε by dsimp [b]; linarith))
  filter_upwards [cap q z zp zu,near] with i hi next
  exact hi.trans_lt next
#print axioms entropy_squeeze
end Green33LiftRecovery
