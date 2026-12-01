import Green51ProjectedTraceFibres
import Green51UniformEmbeddingTransfer

/-! # Complete future word probabilities under arbitrary additive shifts -/

open scoped Pointwise

open Finset Green51FibreBalance Green51SparseOrbitCounts Green51BalancedOmissions
open scoped Classical BigOperators

namespace Green51LabelledCoverPaths

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

noncomputable def shiftedBits {r L : ℕ} (s : Fin r → K) (c : Fin L → Fin r → F) (u : Fin L → K)
    (j : Fin L) (i : Fin r) : F := Algebra.trace F K (u j*s i)+c j i

theorem shifted_row_count {r : ℕ} (s : Fin r → K) (rk : tupleRank s=r) (c v : Fin r → F) :
    (univ.filter (fun b => ∀ i,Algebra.trace F K (b*s i)+c i=v i)).card*2^r=Fintype.card K := by
  classical
  have eqv : univ.filter (fun b => ∀ i,Algebra.trace F K (b*s i)+c i=v i)=
      univ.filter (fun b => ∀ i,Algebra.trace F K (b*s i)=(v-c) i) := by
    ext b
    simp only [mem_filter,mem_univ,true_and,Pi.sub_apply,eq_sub_iff_add_eq]
  rw [eqv]
  exact horizontal_count s rk (v-c)

theorem shifted_word_count {r L : ℕ} (s : Fin r → K) (rk : tupleRank s=r) (c v : Fin L → Fin r → F) :
    sampleCount (fun b => shiftedBits s c b=v)*(2^r)^L=(Fintype.card K)^L := by
  classical
  let opts := fun j => univ.filter (fun b => ∀ i,Algebra.trace F K (b*s i)+c j i=v j i)
  have eqv : sampleCount (fun b => shiftedBits s c b=v)=(Fintype.piFinset opts).card := by
    rw [count_filter]
    apply congrArg Finset.card
    ext b
    simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset,opts,funext_iff,shiftedBits]
  rw [eqv,Fintype.card_piFinset]
  calc
    _ = ∏ j : Fin L,(opts j).card*2^r := by simp [prod_mul_distrib]
    _ = _ := by simp [opts,shifted_row_count s rk]

theorem shifted_word_probability {r L : ℕ} (s : Fin r → K) (rk : tupleRank s=r)
    (c v : Fin L → Fin r → F) :
    event_mean (fun b => shiftedBits s c b=v) = 1/(Fintype.card (Fin L → Fin r → F):ℝ) := by
  have h : (sampleCount (fun b => shiftedBits s c b=v):ℝ)*((2:ℝ)^r)^L=
      (Fintype.card K:ℝ)^L := by exact_mod_cast shifted_word_count s rk c v
  rw [event_card]
  simp only [Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow,Nat.cast_ofNat]
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  simpa only [one_mul] using h

end Green51LabelledCoverPaths

#print axioms Green51LabelledCoverPaths.shiftedBits
#print axioms Green51LabelledCoverPaths.shifted_row_count
#print axioms Green51LabelledCoverPaths.shifted_word_count
#print axioms Green51LabelledCoverPaths.shifted_word_probability
