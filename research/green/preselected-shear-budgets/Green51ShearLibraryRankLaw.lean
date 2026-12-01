import Green51UniformShearLibrary
import Green51BinaryFullRankProducts

/-! # Finite product and limiting success probability for a fixed-dimensional correction library -/

open scoped Pointwise

open Finset Module Green51FibreBalance Green51SparseOrbitCounts Green51BalancedOmissions
open Green51ConditionalPlaneRanks
open scoped Classical BigOperators Topology

namespace Green51ShearLibraries

theorem independent_rate {t r : ℕ} (room : r≤t) :
    event_mean (fun v : Fin r → Fin t → F => LinearIndependent F v) = iidFull r t := by
  classical
  have count : sampleCount (fun v : Fin r → Fin t → F => LinearIndependent F v)=
      ∏ i : Fin r,(2^t-2^(i:ℕ)) := by
    rw [count_filter,←Fintype.card_subtype,←Nat.card_eq_fintype_card]
    have lin := card_linearIndependent (K:=F) (V:=Fin t → F) (by simpa only [finrank_fin_fun] using room)
    simpa only [Nat.card_eq_fintype_card,Fintype.card_fun,ZMod.card,Fintype.card_fin,finrank_fin_fun] using lin
  rw [event_card,count,full_ratio room,prod_div_distrib,Nat.cast_prod]
  simp only [Fintype.card_fun,ZMod.card,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,prod_const,card_univ]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [Nat.cast_sub (Nat.pow_le_pow_right (by decide : 0<2) (i.isLt.le.trans room))]
  push_cast
  rfl

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

theorem fixed_library_law (S : Finset (K×K)) (ind : LinearIndependent F (fun j : S => j.val.1))
    (w : F) (b : ℕ) :
    event_mean (fun B : Fin (S.card+b) → K => controls S (library B) w) =
      ∏ j∈range S.card,(1-(1/2:ℝ)^(b+1+j)) := by
  rw [uniform_columns S ind,independent_rate (by omega),full_product]
  rfl

theorem insufficient_dimension (S : Finset (K×K)) {t : ℕ} (low : t<S.card) (w : F) :
    event_mean (fun B : Fin t → K => controls S (library B) w)=0 := by
  have impossible (B : Fin t → K) : ¬controls S (library B) w := fun h => (Nat.not_le_of_lt low) (library_lower S B w h)
  simp [event_mean,finite_mean,impossible]

theorem library_limit {K : ℕ → Type*} [∀ i,Field (K i)] [∀ i,Fintype (K i)] [∀ i,CharP (K i) 2]
    [∀ i,Algebra F (K i)] (S : (i : ℕ) → Finset (K i×K i))
    (ind : ∀ i,LinearIndependent F (fun j : S i => j.val.1))
    (grow : Filter.Tendsto (fun i => (S i).card) Filter.atTop Filter.atTop) (w : F) (b : ℕ) :
    Filter.Tendsto (fun i => event_mean (fun B : Fin ((S i).card+b) → K i =>
      controls (S i) (library B) w)) Filter.atTop (𝓝 (rankLimit b)) := by
  simpa only [fixed_library_law _ (ind _),finiteProduct,Function.comp_def] using (product_limit b).comp grow

end Green51ShearLibraries

#print axioms Green51ShearLibraries.independent_rate
#print axioms Green51ShearLibraries.fixed_library_law
#print axioms Green51ShearLibraries.insufficient_dimension
#print axioms Green51ShearLibraries.library_limit
