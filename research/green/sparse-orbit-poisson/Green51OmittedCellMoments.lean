import Green51UniformTraceTupleMass
import Green51OrderedCellSamples

/-! # Binomial moments of the number of omitted trace cells -/

open scoped Pointwise

open Finset Green51FibreBalance
open scoped Classical

namespace Green51SparseOrbitCounts

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

noncomputable def omitted {n : ℕ} (D : Finset (K×K)) (w : F) (u : Fin n → K×K) :
    Finset (K×K) := D.filter (fun p => ∀ i,Algebra.trace F K ((u i).1*p.1+(u i).2*p.2)=w)

theorem omitted_mem {n : ℕ} (D : Finset (K×K)) (w : F) (u : Fin n → K×K) (p : K×K) :
    p∈omitted D w u ↔ p∈D ∧ ∀ i,Algebra.trace F K ((u i).1*p.1+(u i).2*p.2)=w := by
  classical
  rw [omitted,mem_filter]

theorem omitted_draws {n r : ℕ} (D : Finset (K×K)) (w : F) (u : Fin n → K×K) :
    distinctDraws (omitted D w u) r=(distinctDraws D r).filter
      (fun x => ∀ i,u i∈passing x (fun _ => w)) := by
  classical
  ext x
  simp only [distinct_draws_mem,mem_filter,omitted_mem,passing_iff]
  constructor
  · rintro ⟨a,inj⟩
    exact ⟨⟨fun j => (a j).1,inj⟩,fun i j => (a j).2 i⟩
  · rintro ⟨⟨a,inj⟩,b⟩
    exact ⟨fun j => ⟨a j,fun i => b i j⟩,inj⟩

theorem joint_histories {r : ℕ} (x : Fin r → K×K) (w : F) (n : ℕ) :
    (univ.filter (fun u : Fin n → K×K => ∀ i,u i∈passing x (fun _ => w))).card=
      (passing x (fun _ => w)).card^n := by
  classical
  have sets : univ.filter (fun u : Fin n → K×K => ∀ i,u i∈passing x (fun _ => w)) =
      draws (passing x (fun _ => w)) n := by
    ext u
    simp [draws,Fintype.mem_piFinset]
  rw [sets,draws_card]

theorem moment_count (D : Finset (K×K)) (w : F) (n r : ℕ) :
    (∑ u : Fin n → K×K,r.factorial*(omitted D w u).card.choose r) =
      ∑ x∈distinctDraws D r,(passing x (fun _ => w)).card^n := by
  classical
  simp_rw [←distinct_draw_count,omitted_draws,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [←joint_histories x w n,card_filter]

end Green51SparseOrbitCounts

#print axioms Green51SparseOrbitCounts.omitted
#print axioms Green51SparseOrbitCounts.omitted_mem
#print axioms Green51SparseOrbitCounts.omitted_draws
#print axioms Green51SparseOrbitCounts.joint_histories
#print axioms Green51SparseOrbitCounts.moment_count
