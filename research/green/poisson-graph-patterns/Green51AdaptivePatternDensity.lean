import Green51CayleyPatternCounts

/-! # One exceptional family for all simple graphs with a prescribed edge budget -/

open scoped Pointwise

open Finset Real Green53BasisHoles Green51SlicePoissonHistogram Green51PoissonCayleyMixing
namespace Green51PoissonPatternCounts
open scoped Classical Pointwise
local notation "Ω" => Green51UniformSliceSpectrum.slice

noncomputable def color_density {n k : ℕ} (A : Finset (Cube n)) (E : Finset (Fin k×Fin k))
    (signs : Fin k×Fin k→Bool) (J : Fin k×Fin k→Finset ℕ) : ℝ :=
  pattern_density E (fun e => chosen_relation A (signs e) (J e))

noncomputable def product_density {k : ℕ} (lam : ℝ) (E : Finset (Fin k×Fin k))
    (signs : Fin k×Fin k→Bool) (J : Fin k×Fin k→Finset ℕ) : ℝ :=
  ∏ e∈E,chosen_prob lam (signs e) (J e)

noncomputable def pattern_failures (n s m : ℕ) (lam ε : ℝ) : Finset (Finset (Cube n)) :=
  (Ω n s).filter fun A => ∃ (k : ℕ) (E : Finset (Fin k×Fin k))
    (signs : Fin k×Fin k→Bool) (J : Fin k×Fin k→Finset ℕ),
    (∀ e∈E,e.1<e.2) ∧ E.card≤ m ∧ ε≤|color_density A E signs J-product_density lam E signs J|

theorem transfer_patterns {n s m : ℕ} {lam ε : ℝ} (hl : 0≤lam) (ep : 0<ε) :
    pattern_failures n s m lam ε⊆cut_failures n s lam (ε/((m:ℝ)+1)) := by
  intro A hA
  obtain ⟨mem,k,E,b,J,ordered,card,bad⟩ := mem_filter.mp hA
  by_contra good
  let δ := ε/((m:ℝ)+1)
  have dp : 0<δ := by dsimp [δ];positivity
  have p (e : Fin k×Fin k) : 0≤chosen_prob lam (b e) (J e) ∧ chosen_prob lam (b e) (J e)≤1 :=
    choose_unit _ (sum_nonneg (fun j _ => by unfold poisson_mass;positivity)) (poisson_cap hl _)
  have est := pattern_estimate E (fun e => chosen_relation A (b e) (J e))
    (fun e => chosen_prob lam (b e) (J e)) ordered (fun e _ => p e)
    (fun e _ U V => signed_cut A U V mem good (b e) (J e))
  change |color_density A E b J-product_density lam E b J|≤E.card*δ at est
  have room : (E.card:ℝ)*δ<((m:ℝ)+1)*δ := mul_lt_mul_of_pos_right
    (lt_of_le_of_lt (by exact_mod_cast card) (lt_add_one _)) dp
  have eq : ((m:ℝ)+1)*δ=ε := by dsimp [δ];field_simp
  linarith only [bad,est,room,eq]

end Green51PoissonPatternCounts

#print axioms Green51PoissonPatternCounts.color_density
#print axioms Green51PoissonPatternCounts.product_density
#print axioms Green51PoissonPatternCounts.pattern_failures
#print axioms Green51PoissonPatternCounts.transfer_patterns
