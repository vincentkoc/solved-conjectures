import Green51AvoidanceTupleMoments
import Green51HiddenFlatDensities

/-! # Likelihood of independent queries drawn from one uniformly chosen flat -/

open scoped Pointwise

namespace Green51HiddenFlatSampling
open Finset Green51FixedCodimensionFlats
open scoped Classical
variable {I V : Type*} [Fintype I] [Fintype V] [DecidableEq V]

noncomputable def votes (s : I → Finset V) {h : ℕ} (a : Fin h → V) : Finset I :=
  witnesses (fun i => (s i)ᶜ) a

theorem votes_iff (s : I → Finset V) {h : ℕ} (a : Fin h → V) (i : I) :
    i∈votes s a ↔ ∀ j,a j∈s i := by simp [votes,witnesses,clean,Fintype.mem_piFinset]

theorem first_votes (h : ℕ) (s : I → Finset V) : ∑ a : Fin h → V,(votes s a).card=∑ i : I,(s i).card^h := by
  simpa only [votes,compl_compl] using first_count h (fun i => (s i)ᶜ)

theorem second_votes (h : ℕ) (s : I → Finset V) :
    ∑ a : Fin h → V,(votes s a).card^2=∑ i : I,∑ j : I,(s i ∩ s j).card^h := by
  simpa only [votes,compl_union,compl_compl] using second_count h (fun i => (s i)ᶜ)

noncomputable def likelihood (s : I → Finset V) {h : ℕ} (a : Fin h → V) :=
  (2:ℝ)^h*((votes s a).card:ℝ)/(Fintype.card I:ℝ)

theorem unit_mean [Nonempty I] (h m : ℕ) (s : I → Finset V) (half : ∀ i,(s i).card=m)
    (size : Fintype.card V=2*m) : ∑ a : Fin h → V,likelihood s a=Fintype.card (Fin h → V) := by
  have p : (0:ℝ)< Fintype.card I := by exact_mod_cast Fintype.card_pos (α:=I)
  have f := first_votes h s
  simp only [half,sum_const,card_univ,nsmul_eq_mul] at f
  have eqn : (∑ a : Fin h → V,((votes s a).card:ℝ))=(Fintype.card I:ℝ)*(m:ℝ)^h := by exact_mod_cast f
  unfold likelihood
  rw [←sum_div,←mul_sum,eqn,Fintype.card_fun,Fintype.card_fin,size]
  push_cast
  rw [mul_pow]
  field_simp [p.ne']

end Green51HiddenFlatSampling

#print axioms Green51HiddenFlatSampling.votes_iff
#print axioms Green51HiddenFlatSampling.first_votes
#print axioms Green51HiddenFlatSampling.second_votes
#print axioms Green51HiddenFlatSampling.unit_mean
