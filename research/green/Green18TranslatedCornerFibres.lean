import Green18PositiveCornerAverage

/-! # Averaging translated pullbacks along a homomorphism -/

namespace Green18TranslatedCornerFibres

open Finset Fintype Green18CentralizerAverages Green18FiniteIndicatorMeans
open Green18PositiveCornerAverage

variable {G D : Type*} [Group G] [Fintype G] [DecidableEq G]
  [AddCommGroup D] [Fintype D] [DecidableEq D]

noncomputable def rooted (A : Finset (G × G)) (g : G) (s : G × G) :=
  bit (s∈A ∧ (g*s.1,s.2)∈A ∧ (s.1,g*s.2)∈A)

noncomputable def frequency (A : Finset (G × G)) (g : G) := mean (rooted A g)

omit [DecidableEq G] in
theorem frequency_bounds (A : Finset (G × G)) (g : G) :
    0 ≤ frequency A g ∧ frequency A g ≤ 1 := bounded _ (fun _ => bit_bounds _)

variable (f : D →+ Additive G)

def shift (v : D × D) : (G × G) ≃ (G × G) :=
  (Equiv.mulLeft (f v.1).toMul).prodCongr (Equiv.mulLeft (f v.2).toMul)

def pullback (A : Finset (G × G)) (s : G × G) : Finset (D × D) :=
  univ.filter (fun v => shift f v s ∈ A)

omit [DecidableEq D] in
theorem shifted_mass (A : Finset (G × G)) :
    mean (fun s => mass (pullback f A s)) = mass A := by
  unfold mass
  simp only [pullback,mem_filter,mem_univ,true_and]
  rw [mean_swap]
  have eq (v : D × D) := transport (shift f v) (fun s => bit (s∈A))
  exact (congrArg mean (funext eq)).trans (constant _)

omit [Fintype G] [DecidableEq D] in
theorem at_point (A : Finset (G × G)) (s : G × G) (v : D × D) (d : D) :
    atRoot (pullback f A s) d v = rooted A (f d).toMul (shift f v s) := by
  simp only [atRoot,rooted,pullback,mem_filter,mem_univ,true_and]
  congr 1
  have h (a : D) : (f (a+d)).toMul = (f d).toMul * (f a).toMul := by
    rw [add_comm a d, map_add]
    rfl
  change ((_ ∈ A ∧ ((f (v.1+d)).toMul*s.1,(f v.2).toMul*s.2) ∈ A ∧
    ((f v.1).toMul*s.1,(f (v.2+d)).toMul*s.2) ∈ A) = _)
  rw [h,h]
  simp only [mul_assoc]
  rfl

omit [DecidableEq D] in
theorem shifted_count (A : Finset (G × G)) :
    mean (fun s => count (pullback f A s)) = mean (fun d => frequency A (f d).toMul) := by
  simp only [count]
  rw [mean_swap]
  congr 1
  funext d
  change mean (fun s => mean (fun v => atRoot (pullback f A s) d v)) = _
  simp_rw [at_point]
  rw [mean_swap]
  simp_rw [transport,constant,frequency]

theorem transfer (A : Finset (G × G)) {η : ℝ} (hη : 0<η) :
    coefficient η * (mass A-η) ≤ mean (fun d => frequency A (f d).toMul) := by
  have h := mean_mono (fun s => affine_bound hη (pullback f A s))
  simpa only [scale,sub,shifted_mass,constant,shifted_count] using h

end Green18TranslatedCornerFibres

#print axioms Green18TranslatedCornerFibres.transfer
