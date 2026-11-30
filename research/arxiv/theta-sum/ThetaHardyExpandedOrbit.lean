import ThetaHardyExpansionCost
import ThetaHardyRowExpansionLimit

/-! The full orbit characteristic function retains exponential damping after every row interaction. -/
noncomputable section
open Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyExpandedOrbit
open ThetaProfiniteUnits ThetaHardyPowerFunction ThetaHardyPrimeLinearization
open ThetaHardyIndependentShifts ThetaHardyPrimeDamping ThetaHardyOrbitProduct
open ThetaHardyRowExpansionLimit ThetaHardyExpansionCost ThetaHardyInteractionProduct
open ThetaHardyUntouchedCoordinates ThetaHardyRowFactors ThetaHardyRowInteractions
open ThetaHardyDivisorMass ThetaHardyFlipTerms

lemma baseline_eq (d t : ℝ) (x : G) (s : List Choice) :
    baseline d t x s=wave (t*mark d x)*(s.map (fun c => wave (t*displacement d x c))).prod := by
  have eq (l : List Choice) : wave (t*(l.map (displacement d x)).sum)=
      (l.map (fun c => wave (t*displacement d x c))).prod := by
    induction l with
    | nil => simp [wave]
    | cons c l ih => simp only [List.map_cons,List.sum_cons,mul_add,add_wave,ih,List.prod_cons]
  simp only [baseline,mul_add,add_wave,eq]

lemma waves (R : Finset (ℕ×ℕ)) (f : ℕ×ℕ → ℝ) (t : ℝ) :
    wave (t*∑ z∈R,f z)=∏ z∈R,wave (t*f z) := by
  induction R using Finset.induction_on with
  | empty => simp [wave]
  | @insert z R hz ih => rw [sum_insert hz,prod_insert hz,mul_add,add_wave,ih]

theorem bound {d t ρ σ : ℝ} (hd : 0<d) (ht : 0≤t) (hr : 0<ρ) (one : ρ≤1) (hs : 0≤σ)
    (l : List Prime) (nd : (l.map Subtype.val).Nodup) (sc : ∀ p∈l,scale p.1 d≤σ)
    (small : (l.length:ℝ)*(2*ρ⁻¹*σ)≤1/2) (x : G)
    (damp : ∀ p∈l,‖single (fun c => wave (t*displacement d x c)) p‖≤ρ) :
    ‖draw l (direct d t x)‖≤ρ^l.length*exp ((2*t)*(2*((l.length:ℝ)*(2*ρ⁻¹*σ))^2)*(∑' z,mass d z)) := by
  have len : (bank l).card=l.length := by simp only [bank,List.toFinset_card_of_nodup nd,List.length_map]
  let a (c : Choice) := wave (t*displacement d x c)
  let b := wave (t*mark d x)
  have ub : ‖b‖=1 := unit_wave _
  apply le_of_tendsto (limit hd t x l).norm
  apply Eventually.of_forall
  intro R
  let u (z : ℕ×ℕ) := row (bank l) ht d z x
  let J := R.toList.map u
  let F (s : List Choice) := (s.map a).prod*(J.map (fun v => factor v s)).prod
  have same : draw l (approximant d t x R)=b*draw l F := by
    rw [←linear]
    apply draw_eq
    intro s ident
    have ns : (s.map Choice.prime).Nodup := ident ▸ nd
    have mem (c : Choice) (hc : c∈s) : c.prime∈bank l := List.mem_toFinset.mpr (ident ▸ List.mem_map_of_mem hc)
    have e (z : ℕ×ℕ) : factor (u z) s=wave (t*error d z x s) := factor_eq _ ht d z x s ns mem
    simp only [approximant,baseline_eq,waves,F,J,List.map_map,Function.comp_def,Finset.prod_map_toList,e]
    dsimp only [a,b]
    ring
  rw [same,norm_mul,ub,one_mul]
  have H := ThetaHardyInteractionProduct.estimate l a hr one (fun c => (unit_wave _).le) damp J ∅
    (fun _ => (1:ℂ)) (H:=1) zero_le_one (fun _ => by simp)
  have free : freeCount ∅ l=l.length := by simp [freeCount]
  have H' : ‖draw l F‖≤ρ^l.length*(∏ z∈R,cost ρ l (u z)) := by
    simpa only [F,J,List.map_map,Function.comp_def,Finset.prod_map_toList,free,mul_one] using H
  apply H'.trans (mul_le_mul_of_nonneg_left _ (pow_nonneg hr.le _))
  have P := product l nd hd ht hr hs sc (len ▸ small) x R
  simpa only [len] using P

#print axioms bound
end Arxiv.«2501.03234».ThetaHardyExpandedOrbit
