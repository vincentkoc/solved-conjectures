import AtiyahPhysicalCone

/-! A local edge test for space polygons, with an explicit bound on the slope. -/

namespace AtiyahSutcliffe.Cone

private def step (δ : ℝ) (a b : Point) : Prop :=
  0 < (b-a) 2 ∧ ‖horizontal (b-a)‖ ≤ 2*δ*(b-a) 2

private theorem horizontal_add (u v : Point) :
    horizontal (u+v) = horizontal u+horizontal v := by
  simp [horizontal, add_mul]
  ring

private theorem step_trans (δ : ℝ) (a b c : Point) (ab : step δ a b) (bc : step δ b c) :
    step δ a c := by
  obtain ⟨ap, ae⟩ := ab
  obtain ⟨bp, be⟩ := bc
  have eq : c-a = (c-b)+(b-a) := by abel
  have co : (c-a) 2 = (c-b) 2 + (b-a) 2 := by rw [eq]; rfl
  refine ⟨co ▸ add_pos bp ap, ?_⟩
  calc
    ‖horizontal (c-a)‖ = ‖horizontal (c-b)+horizontal (b-a)‖ := by rw [eq, horizontal_add]
    _ ≤ ‖horizontal (c-b)‖ + ‖horizontal (b-a)‖ := norm_add_le ..
    _ ≤ 2*δ*(c-b) 2 + 2*δ*(b-a) 2 := add_le_add be ae
    _ = _ := by rw [co]; ring

theorem adjacent_cone {m : ℕ} (x : Fin (m+1) → Point) {δ : ℝ}
    (edges : ∀ i : Fin m, 0 < (x i.succ-x i.castSucc) 2 ∧
      ‖horizontal (x i.succ-x i.castSucc)‖ ≤ 2*δ*(x i.succ-x i.castSucc) 2) : ChordCone x δ := by
  let _ : IsTrans Point (step δ) := ⟨step_trans δ⟩
  intro i j h
  exact (Fin.liftFun_iff_succ (step δ)).mpr edges h

theorem original_edges {m : ℕ} (x : Fin (m+1) → Point) {δ : ℝ} (hd : 0≤δ)
    (edges : ∀ i : Fin m, 0 < (x i.succ-x i.castSucc) 2 ∧
      ‖horizontal (x i.succ-x i.castSucc)‖ ≤ 2*δ*(x i.succ-x i.castSucc) 2)
    (budget : (1+δ)^m < 2) : LinearIndependent ℂ (pointPolynomial x) :=
  original_cone x hd (adjacent_cone x edges) (by simpa using budget)

theorem original_logarithmic_slope {m : ℕ} (x : Fin (m+1) → Point) {s : ℝ} (hs : 0 ≤ s)
    (edges : ∀ i : Fin m, 0 < (x i.succ-x i.castSucc) 2 ∧
      ‖horizontal (x i.succ-x i.castSucc)‖ ≤ s*(x i.succ-x i.castSucc) 2)
    (width : (m:ℝ)*s < 2*Real.log 2) : LinearIndependent ℂ (pointPolynomial x) := by
  apply original_edges x (δ := s/2) (by positivity)
  · simpa only [show 2*(s/2)=s by ring] using edges
  · have h := Real.add_one_le_exp (s/2)
    calc
      (1+s/2)^m ≤ (Real.exp (s/2))^m := pow_le_pow_left₀ (by positivity) (by linarith) m
      _ = Real.exp ((m:ℝ)*(s/2)) := (Real.exp_nat_mul ..).symm
      _ < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr (by linarith)
      _ = 2 := Real.exp_log (by norm_num)

theorem source_target : (type_of% @AtiyahSutcliffe.conjecture_one) =
    (∀ {n : ℕ} (x : Fin n → Point), Function.Injective x →
      LinearIndependent ℂ (pointPolynomial x)) := rfl

#print axioms AtiyahSutcliffe.Cone.adjacent_cone
#print axioms AtiyahSutcliffe.Cone.original_edges
#print axioms AtiyahSutcliffe.Cone.original_logarithmic_slope
#print axioms AtiyahSutcliffe.Cone.source_target

end AtiyahSutcliffe.Cone
