import Green39CouponWindow
import Green39FixedConfidenceThreshold

/-! # Sharp second-order fixed-confidence cost optimized over the ambient group -/

open Real Finset Filter Topology Green39CouponWindowOrders Green39CouponWindowScale Green39CouponWindow
open Green39IndependentSliceProbability
open scoped Pointwise Classical

namespace Green39OptimalFixedConfidence

def feasible (k m : ℕ) (ρ : ℝ) : Prop :=
  ∃ (G : Type) (_ : Fintype G) (_ : AddCommGroup G), (Fintype.card G).sqrt=k ∧
    Green39FixedConfidenceThreshold.feasible G k m ρ

noncomputable def minimum (k : ℕ) (ρ : ℝ) : ℕ :=
  if h : ∃ m, feasible k m ρ then Nat.find h else 0

noncomputable def location (ρ : ℝ) : ℝ := -log (-log ρ)

theorem profile_strict : StrictMono profile := fun _ _ h => exp_lt_exp.mpr (neg_lt_neg (exp_lt_exp.mpr (neg_lt_neg h)))

theorem inverse {ρ : ℝ} (rp : 0<ρ) (ro : ρ<1) : profile (location ρ)=ρ := by
  unfold profile location
  rw [neg_neg,exp_log (neg_pos.mpr (log_neg rp ro)),neg_neg,exp_log rp]

theorem envelope (c : ℝ) {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ k : ℕ in atTop,
      (∀ (G : Type*) [Fintype G] [AddCommGroup G], k^2≤Fintype.card G →
        ∀ T : Finset G, T.card≤budget c k → chance (fun A => A+T=univ) k < profile c+ε) ∧
      (∃ N : ℕ, ∃ hN : 0<N, letI : NeZero N := ⟨hN.ne'⟩
        N.sqrt=k ∧ ∃ T : Finset (ZMod N), T.card≤budget c k ∧
          profile c-ε < chance (fun A => A+T=univ) k) := by
  filter_upwards [upper c,lower c,(upper_limit c).eventually_lt_const (lt_add_of_pos_right _ ep),
    (lower_limit c).eventually (lt_mem_nhds (sub_lt_self _ ep))] with k high low hi lo
  refine ⟨fun G _ _ fit T cap => (high G fit T cap).trans_lt hi,?_⟩
  obtain ⟨N,np,sq,T,cap,bound⟩ := low
  exact ⟨N,np,sq,T,cap,lo.trans_le bound⟩

theorem bracket {ρ l u : ℝ} (rp : 0<ρ) (ro : ρ<1) (left : l<location ρ) (right : location ρ<u) :
    ∀ᶠ k : ℕ in atTop, budget l k < minimum k ρ ∧ minimum k ρ ≤ budget u k := by
  have low : profile l < ρ := (profile_strict left).trans_eq (inverse rp ro)
  have high : ρ < profile u := (inverse rp ro).symm.trans_lt (profile_strict right)
  filter_upwards [upper l,lower u,(upper_limit l).eventually_lt_const low,
    (lower_limit u).eventually (lt_mem_nhds high)] with k all witness less more
  obtain ⟨N,np,sq,T,cap,ok⟩ := witness
  let : NeZero N := ⟨np.ne'⟩
  have yes : feasible k (budget u k) ρ := by
    refine ⟨ZMod N,inferInstance,inferInstance,by simpa only [ZMod.card] using sq,T,cap,?_⟩
    simpa only [eq_univ_iff_forall,Finset.mem_add] using more.le.trans ok
  let ex : ∃ m, feasible k m ρ := ⟨_,yes⟩
  rw [minimum,dif_pos ex]
  refine ⟨?_,Nat.find_min' ex yes⟩
  by_contra! bad
  obtain ⟨G,iF,iG,gsq,V,vc,prob⟩ := Nat.find_spec ex
  have order : k^2≤Fintype.card G := (Nat.eq_sqrt'.mp gsq.symm).1
  exact (not_le_of_gt less) (prob.trans (all G order V (vc.trans bad)))

theorem limit {ρ : ℝ} (rp : 0<ρ) (ro : ρ<1) :
    Tendsto (fun k : ℕ => (minimum k ρ:ℝ)/k-log k+log (log k)) atTop (𝓝 (location ρ)) := by
  apply tendsto_order.2
  constructor
  · intro l lt
    filter_upwards [bracket rp ro lt (lt_add_one (location ρ)),eventually_ge_atTop (1:ℕ)] with k ⟨low,_⟩ kp
    have kr : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
    have val : (k:ℝ)*level l k<(minimum k ρ:ℝ) := Nat.lt_of_floor_lt low
    have frac : level l k<(minimum k ρ:ℝ)/k := (lt_div_iff₀ kr).mpr (by linarith only [val,mul_comm (k:ℝ) (level l k)])
    unfold level at frac
    linarith only [frac]
  · intro u gt
    let b := (location ρ+u)/2
    have below : location ρ<b := by dsimp [b];linarith
    have above : b<u := by dsimp [b];linarith
    filter_upwards [bracket rp ro (sub_one_lt (location ρ)) below,(level_top b).eventually_ge_atTop 0,
      eventually_ge_atTop (1:ℕ)] with k ⟨_,high⟩ active kp
    have kr : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
    have val := (Nat.cast_le (α:=ℝ)).mpr high |>.trans (Nat.floor_le (mul_nonneg kr.le active))
    have frac : (minimum k ρ:ℝ)/k≤level b k := (div_le_iff₀ kr).mpr (by linarith only [val,mul_comm (k:ℝ) (level b k)])
    unfold level at frac
    linarith only [frac,above]

#print axioms envelope
#print axioms bracket
#print axioms limit

end Green39OptimalFixedConfidence
