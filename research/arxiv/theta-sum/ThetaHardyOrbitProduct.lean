import ThetaHardyIndependentShifts

/-! Characteristic functions for joint prime-coordinate translations. -/
noncomputable section
open Real Finset
namespace Arxiv.«2501.03234».ThetaHardyOrbitProduct
open ThetaHardyIndependentShifts ThetaHardyPrimeDamping ThetaHardyPrimeLinearization
open ThetaProfiniteUnits ThetaHardyPowerFunction ThetaHardyFlipTerms ThetaHardyOrbitDisplacement

lemma unit_wave (x : ℝ) : ‖wave x‖=1 := Complex.norm_exp_ofReal_mul_I _
lemma add_wave (x y : ℝ) : wave (x+y)=wave x*wave y := by
  simp only [wave,Complex.ofReal_add,add_mul,Complex.exp_add]
lemma close_wave (x y : ℝ) : ‖wave x-wave y‖≤|x-y| := by
  rw [show wave x-wave y=(wave (x-y)-1)*wave y by
    rw [sub_mul,one_mul,←add_wave,sub_add_cancel],norm_mul,unit_wave,mul_one]
  simpa only [wave,mul_comm (Complex.I),Real.norm_eq_abs] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x:=x-y))

def direct (d t : ℝ) (x : G) (s : List Choice) := wave (t*mark d (joint s*x))
def baseline (d t : ℝ) (x : G) (s : List Choice) :=
  wave (t*(mark d x+(s.map (displacement d x)).sum))

lemma factors (l : List Prime) (d t : ℝ) (x : G) :
    draw l (baseline d t x)=wave (t*mark d x)*
      (l.map (single (fun c => wave (t*displacement d x c)))).prod := by
  have row (s : List Choice) : wave (t*(s.map (displacement d x)).sum)=
      (s.map (fun c => wave (t*displacement d x c))).prod := by
    induction s with
    | nil => simp [wave]
    | cons c s ih => simp only [List.map_cons,List.sum_cons,mul_add,add_wave,ih,List.prod_cons]
  change draw l (fun s => wave (t*(mark d x+(s.map (displacement d x)).sum)))=_
  simp only [mul_add,add_wave,row,linear,multiply]

theorem approximation {d z t : ℝ} (hd : 0<d) (hz : 0≤z) (ht : 0≤t)
    (l : List Prime) (nodup : (l.map Subtype.val).Nodup) (small : ∀ p∈l,scale p.1 d≤z) (x : G) :
    ‖draw l (direct d t x)-draw l (baseline d t x)‖≤t*(budget d*z^2*l.length^2) := by
  rw [←subtract]
  apply norm_bound
  intro s ident
  have diff : s.Pairwise (fun c e => c.prime≠e.prime) := by
    have h : (s.map Choice.prime).Nodup := ident ▸ nodup
    simpa only [List.Nodup,List.pairwise_map] using h
  have bd (c : Choice) (hc : c∈s) : scale c.prime d≤z := by
    have mem : c.prime∈l.map Subtype.val := ident ▸ List.mem_map_of_mem hc
    obtain ⟨p,hp,e⟩ := List.mem_map.mp mem
    exact e ▸ small p hp
  have len : s.length=l.length := by simpa only [List.length_map] using congrArg List.length ident
  have H := joint_error hd hz s diff bd x
  rw [len] at H
  apply (close_wave ..).trans
  rw [←mul_sub,abs_mul,abs_of_nonneg ht]
  apply mul_le_mul_of_nonneg_left _ ht
  simpa only [sub_add_eq_sub_sub] using H

theorem estimate {d z t ρ : ℝ} (hd : 0<d) (hz : 0≤z) (ht : 0≤t) (hρ : 0≤ρ)
    (l : List Prime) (nodup : (l.map Subtype.val).Nodup) (small : ∀ p∈l,scale p.1 d≤z)
    (x : G) (damp : ∀ p∈l,‖single (fun c => wave (t*displacement d x c)) p‖≤ρ) :
    ‖draw l (direct d t x)‖≤ρ^l.length+t*(budget d*z^2*l.length^2) := by
  let f := single (fun c => wave (t*displacement d x c))
  have cap (u : List Prime) (h : ∀ p∈u,‖f p‖≤ρ) : ‖(u.map f).prod‖≤ρ^u.length := by
    induction u with
    | nil => simp
    | cons p u ih =>
      simp only [List.map_cons,List.prod_cons,norm_mul,List.length_cons,pow_succ']
      exact mul_le_mul (h p (by simp)) (ih (fun e he => h e (List.mem_cons_of_mem p he))) (norm_nonneg _) hρ
  have bas : ‖draw l (baseline d t x)‖≤ρ^l.length := by
    rw [factors,norm_mul,unit_wave,one_mul]
    exact cap l damp
  exact (norm_le_insert' _ _).trans (add_le_add bas (approximation hd hz ht l nodup small x))

#print axioms approximation
#print axioms estimate
end Arxiv.«2501.03234».ThetaHardyOrbitProduct
