import ThetaHardyInteractionCharges

/-! A finite product expansion preserves damping on coordinates outside each interaction. -/
noncomputable section
namespace Arxiv.«2501.03234».ThetaHardyInteractionProduct
open ThetaHardyUntouchedCoordinates ThetaHardyInteractionCharges ThetaHardyIndependentShifts
open ThetaHardyPrimeLinearization

structure Interaction where
  support : Finset ℕ
  term : List Choice → ℂ
  size : ℝ
  nonneg : 0≤ size
  bounded : ∀ s, ‖term s‖≤ size

def factor (u : Interaction) (s : List Choice) := 1+u.term (retained u.support s)
def cost (ρ : ℝ) (l : List Prime) (u : Interaction) := 1+u.size*ρ⁻¹^(used u.support l)

theorem estimate (l : List Prime) (a : Choice → ℂ) {ρ : ℝ} (pos : 0<ρ) (one : ρ≤1)
    (unit : ∀ c,‖a c‖≤1) (damp : ∀ p∈l,‖single a p‖≤ρ) (J : List Interaction)
    (D : Finset ℕ) (A : List Choice → ℂ) {H : ℝ} (hH : 0≤H) (cap : ∀ s,‖A s‖≤H) :
    ‖draw l (fun s => (s.map a).prod*A (retained D s)*(J.map (fun u => factor u s)).prod)‖≤
      ρ^(freeCount D l)*H*(J.map (cost ρ l)).prod := by
  induction J generalizing D A H with
  | nil => simpa using bound l D a A pos.le hH unit cap damp
  | cons u J ih =>
    let F (s : List Choice) := (s.map a).prod*A (retained D s)*(J.map (fun v => factor v s)).prod
    let B (s : List Choice) := A (retained D s)*u.term (retained u.support s)
    let G (s : List Choice) := (s.map a).prod*B (retained (D∪u.support) s)*(J.map (fun v => factor v s)).prod
    have eq (s : List Choice) :
        (s.map a).prod*A (retained D s)*((u::J).map (fun v => factor v s)).prod=F s+G s := by
      simp only [List.map_cons,List.prod_cons,F,G,B,factor,restrict_union_left,restrict_union_right]
      ring
    have bcap (s : List Choice) : ‖B s‖≤H*u.size := by
      exact (norm_mul ..).le.trans (mul_le_mul (cap _) (u.bounded _) (norm_nonneg _) hH)
    have hF : ‖draw l F‖≤_ := ih D A hH cap
    have hG : ‖draw l G‖≤_ := ih (D∪u.support) B (mul_nonneg hH u.nonneg) bcap
    have T : 0≤(J.map (cost ρ l)).prod := by
      apply List.prod_nonneg
      intro r hr
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hr
      exact add_nonneg zero_le_one (mul_nonneg v.nonneg (pow_nonneg (inv_nonneg.mpr pos.le) _))
    rw [show (fun s => (s.map a).prod*A (retained D s)*((u::J).map (fun v => factor v s)).prod)=_ from funext eq,split_draw]
    simp only [List.map_cons,List.prod_cons]
    apply (norm_add_le ..).trans ((add_le_add hF hG).trans _)
    have z := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (price pos one D u.support l) (mul_nonneg hH u.nonneg)) T
    apply (add_le_add le_rfl z).trans_eq
    change ρ^freeCount D l*H*(J.map (cost ρ l)).prod+
      (ρ^freeCount D l*ρ⁻¹^used u.support l)*(H*u.size)*(J.map (cost ρ l)).prod=
      ρ^freeCount D l*H*((1+u.size*ρ⁻¹^used u.support l)*(J.map (cost ρ l)).prod)
    ring

#print axioms estimate
end Arxiv.«2501.03234».ThetaHardyInteractionProduct
