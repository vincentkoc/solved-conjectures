import Green51SlicePopularDeviations

/-! # A deterministic tail bound for the ordered representation histogram -/

open scoped Pointwise

open Finset Green53BasisHoles Green51PopularLayers Green51PopularGraphDimensions Green51UniformSliceSpectrum
namespace Green51UniformSliceConcentration
open scoped Classical Pointwise

theorem total_representations {n : ℕ} (A : Finset (Cube n)) :
    (∑ a : Cube n, (representatives A a).card)=A.card^2 := by
  simp only [representatives,card_filter]
  rw [sum_comm]
  have shifted (x : Cube n) : (∑ a : Cube n, if a+x∈A then 1 else 0)=A.card := by
    calc _ = ∑ z : Cube n, if z∈A then 1 else 0 := Fintype.sum_equiv (Equiv.addRight x) _ _ (fun _ => rfl)
         _ = _ := by simp
  simp_rw [shifted];simp [sq]

theorem tail_capacity {n : ℕ} (A : Finset (Cube n)) (h : ℕ) : h*punctured_layer A h≤A.card^2 := by
  let P := (popular A h).erase 0
  calc _ = ∑ _a ∈ P,h := by simp [P,punctured_layer,mul_comm]
       _ ≤ ∑ a∈P,(representatives A a).card := sum_le_sum fun a ha =>
         (mem_filter.mp (mem_of_mem_erase ha)).2
       _ ≤ ∑ a : Cube n,(representatives A a).card :=
         sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros;omega)
       _ = _ := total_representations A

theorem layer_mean_bounds {n s : ℕ} (room : s≤Fintype.card (Cube n)) (h : ℕ) :
    0≤layer_mean n s h ∧ (h:ℝ)*layer_mean n s h≤(s:ℝ)^2 := by
  have d : (0:ℝ)<(slice n s).card := by rw [slice_card];exact_mod_cast Nat.choose_pos room
  constructor
  · unfold layer_mean;positivity
  · rw [layer_mean,←mul_div_assoc,div_le_iff₀ d,mul_sum]
    calc _ ≤ ∑ _A∈slice n s,(s:ℝ)^2 := by
               apply sum_le_sum
               intro A hA
               have p := tail_capacity A h
               rw [(mem_powersetCard.mp hA).2] at p
               exact_mod_cast p
         _ = _ := by simp [mul_comm]

theorem late_threshold {n s h H : ℕ} (room : s≤Fintype.card (Cube n)) (A : Finset (Cube n))
    (hA : A∈slice n s) {τ : ℝ} (pos : 0<τ) (budget : (s:ℝ)^2≤τ*H) (late : H<h) :
    |(punctured_layer A h:ℝ)-layer_mean n s h|<τ := by
  have p := tail_capacity A h
  rw [(mem_powersetCard.mp hA).2] at p
  have p' : (h:ℝ)*(punctured_layer A h:ℝ)≤(s:ℝ)^2 := by exact_mod_cast p
  have m := layer_mean_bounds room h
  have order : τ*(H:ℝ)<τ*(h:ℝ) := mul_lt_mul_of_pos_left (by exact_mod_cast late) pos
  have hpos : (0:ℝ)<h := by exact_mod_cast (show 0<h by omega)
  have pb : (punctured_layer A h:ℝ)<τ :=
    lt_of_mul_lt_mul_left (by simpa only [mul_comm τ (h:ℝ)] using (p'.trans budget).trans_lt order) hpos.le
  have mb : layer_mean n s h<τ :=
    lt_of_mul_lt_mul_left (by simpa only [mul_comm τ (h:ℝ)] using (m.2.trans budget).trans_lt order) hpos.le
  rw [abs_lt]
  have : (0:ℝ)≤punctured_layer A h := by positivity
  constructor <;> linarith only [pb,mb,m.1,this]

end Green51UniformSliceConcentration

#print axioms Green51UniformSliceConcentration.total_representations
#print axioms Green51UniformSliceConcentration.tail_capacity
#print axioms Green51UniformSliceConcentration.layer_mean_bounds
#print axioms Green51UniformSliceConcentration.late_threshold
