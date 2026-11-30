import ThetaHardyMixedPrimeDifferences

/-! Linear approximation to simultaneous prime-coordinate translations, with uniform quadratic error. -/
noncomputable section
open Real
namespace Arxiv.«2501.03234».ThetaHardyPrimeLinearization
open ThetaProfiniteUnits ThetaHardyTranslatedRows ThetaHardyPowerFunction ThetaHardyFlipTerms
open ThetaHardyOrbitDisplacement ThetaHardyMixedPrimeDifferences

structure Choice where
  prime : ℕ
  hp : prime.Prime
  unit : (ZMod prime)ˣ

def translation (c : Choice) : G := shift c.hp c.unit
def displacement (d : ℝ) (x : G) (c : Choice) := mark d (translation c*x)-mark d x
def joint (l : List Choice) := (l.map translation).prod

lemma telescope {d z : ℝ} (hd : 0<d) (hz : 0≤z) (c : Choice) (hc : scale c.prime d≤z)
    (l : List Choice) (distinct : ∀ e∈l,c.prime≠e.prime) (bound : ∀ e∈l,scale e.prime d≤z) (x : G) :
    |displacement d (joint l*x) c-displacement d x c|≤2*budget d*z^2*l.length := by
  induction l generalizing x with
  | nil => simp [joint]
  | cons e l ih =>
    have cd := distinct e (by simp)
    have H := mixed c.hp e.hp cd c.unit e.unit hd (joint l*x)
    have small := mul_le_mul hc (bound e (by simp)) (scale_pos e.hp d).le hz
    have H' : |displacement d (translation e*(joint l*x)) c-displacement d (joint l*x) c|≤2*budget d*z^2 := by
      apply H.trans
      rw [mul_assoc (2*budget d),sq]
      apply mul_le_mul_of_nonneg_left small
      linarith only [two_le d]
    have I := ih (fun f hf => distinct f (List.mem_cons_of_mem e hf))
      (fun f hf => bound f (List.mem_cons_of_mem e hf)) x
    rw [show joint (e::l)*x=translation e*(joint l*x) by simp [joint,mul_assoc]]
    apply (abs_sub_le _ (displacement d (joint l*x) c) _).trans ((add_le_add H' I).trans_eq ?_)
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    ring

theorem joint_error {d z : ℝ} (hd : 0<d) (hz : 0≤z) (l : List Choice)
    (different : l.Pairwise (fun c e => c.prime≠e.prime)) (bound : ∀ c∈l,scale c.prime d≤z) (x : G) :
    |mark d (joint l*x)-mark d x-(l.map (displacement d x)).sum|≤budget d*z^2*l.length^2 := by
  induction l with
  | nil => simp [joint]
  | cons c l ih =>
    obtain ⟨dist,dis⟩ := List.pairwise_cons.mp different
    have one := telescope hd hz c (bound c (by simp)) l dist
      (fun f hf => bound f (List.mem_cons_of_mem c hf)) x
    have rest := ih dis (fun f hf => bound f (List.mem_cons_of_mem c hf))
    rw [show joint (c::l)*x=translation c*(joint l*x) by simp [joint,mul_assoc]]
    simp only [List.map_cons,List.sum_cons]
    rw [show mark d (translation c*(joint l*x))-mark d x-
      (displacement d x c+(l.map (displacement d x)).sum)=
      (displacement d (joint l*x) c-displacement d x c)+
      (mark d (joint l*x)-mark d x-(l.map (displacement d x)).sum) by unfold displacement;ring]
    apply (abs_add_le ..).trans ((add_le_add one rest).trans ?_)
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    nlinarith only [mul_nonneg (show 0≤budget d by linarith only [two_le d]) (sq_nonneg z)]

#print axioms joint_error
end Arxiv.«2501.03234».ThetaHardyPrimeLinearization
