import Green51PhysicalShearLibrary
import Green51ShearLibraryRankTail
import Green51PreselectedShearBounds
import Green51ActualSurvivorDeviation
import Green51SparseAdaptiveRepairWindow

/-! # Finite upper and lower error bounds for choosing the shear library before the prefix -/

open scoped Pointwise

open Finset Green51FibreBalance Green51SparseOrbitCounts Green51PowerOrbitOptima Green51RandomCubicWindow
open Green51LabelledOmissions Green51AdaptiveShearRepair Green51RepairCapacity Green51BalancedOmissions
open Green51SparseCoverTime
open scoped Classical

namespace Green51ShearLibraries

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

theorem population_load (m e n : ℕ) :
    ((cells K (2^(e+m)-3)).card:ℝ)*rate n=loadAt K m e n := by
  simp only [cells,card_product,card_univ,Nat.cast_mul,loadAt]
  ring

theorem nonzero_population (d : ℕ) (p : K×K) (mem : p∈cells K d) : p.1≠0 := by
  obtain ⟨a,_,eq⟩ := mem_image.mp (mem_product.mp mem).1
  exact eq ▸ pow_ne_zero _ a.ne_zero

theorem offline_upper {m n : ℕ} (hm : 2 ≤ m) (dim : Fintype.card K=2^m) (e a b : ℕ)
    (z : (Fin n → Kˣ×K) → Fin n → K) (gap : loadAt K m e n < (a:ℝ)) :
    ∃ B : Fin (a+b) → K,
      event_mean (fun v => ¬physicalLibrary (library B) m e (z v) v) ≤
      event_mean (fun v => ¬shatters m e (z v) v)+loadAt K m e n/((a:ℝ)-loadAt K m e n)^2+(1/2:ℝ)^b := by
  let d := 2^(e+m)-3
  let w := -(Algebra.trace F K 1+1)
  let S := fun v : Fin n → Kˣ×K => rowLabels (cells K d) w v
  let bad := fun v => ¬shatters m e (z v) v ∨ a<(S v).card
  have high : event_mean (fun v => a<(S v).card)≤loadAt K m e n/((a:ℝ)-loadAt K m e n)^2 := by
    obtain ⟨first,second⟩ := row_moments (cells K d) (nonzero_population d) w n
    rw [population_load (K:=K) m e n] at first second
    have h := high_load (fun v => ((S v).card:ℝ)) gap first second
    simpa only [Nat.cast_lt] using h
  have off := offline_choice (fun v (B : Fin (a+b) → K) => ¬physicalLibrary (library B) m e (z v) v)
    bad (show 0≤(1/2:ℝ)^b by positivity) (by
      intro v live
      have h : shatters m e (z v) v ∧ (S v).card≤a := by simpa [bad] using live
      have ind := necessary_rank hm dim (z v) e v h.1
      have good := slack_bound (S v) ind w (Nat.add_le_add_right h.2 b)
      simpa only [physical_iff hm dim] using good)
  obtain ⟨B,works⟩ := off
  refine ⟨B,works.trans (add_le_add ?_ le_rfl)⟩
  exact (union_upper _ _ _ (fun _ h => h)).trans (add_le_add le_rfl high)

theorem offline_lower {m n t : ℕ} (hm : 2 ≤ m) (dim : Fintype.card K=2^m) (e : ℕ)
    (z : (Fin n → Kˣ×K) → Fin n → K) (B : Fin t → K) (gap : ((t+1:ℕ):ℝ)<loadAt K m e n) :
    event_mean (fun v => physicalLibrary (library B) m e (z v) v) ≤
      loadAt K m e n/(loadAt K m e n-(t+1:ℕ))^2 := by
  let d := 2^(e+m)-3
  let w := -(Algebra.trace F K 1+1)
  let S := fun v : Fin n → Kˣ×K => rowLabels (cells K d) w v
  have h := lower_survivors (cells K d) (nonzero_population d) w n (t+1) (by simpa only [d,population_load] using gap)
  rw [population_load (K:=K) m e n] at h
  apply le_trans _ h
  apply finite_mean_mono
  intro v
  by_cases ok : physicalLibrary (library B) m e (z v) v
  · have low := library_lower (S v) B w ((physical_iff hm dim e (z v) v _).mp ok)
    have few : (rowLabels (cells K d) w v).card<t+1 := by change (S v).card<t+1;omega
    simp [ok,few]
  · simp only [ok,if_false]
    split_ifs <;> norm_num

end Green51ShearLibraries

#print axioms Green51ShearLibraries.population_load
#print axioms Green51ShearLibraries.nonzero_population
#print axioms Green51ShearLibraries.offline_upper
#print axioms Green51ShearLibraries.offline_lower
