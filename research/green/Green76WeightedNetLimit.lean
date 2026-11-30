import Green76SeparatedNetProfiles
import Mathlib.Analysis.Subadditive

/-! The limiting worst-case weighted rectangle-net cost is determined by finite inputs. -/

namespace Green76WeightedNetLimit

open Finset Green76 Green76TranslatedRectangleNets Green76SeparatedNetProfiles
open Set Filter Topology

/-- Worst forced cost among all inputs of size `n`. A point outside the
input costs one for membership in the net and a further `c` units. -/
noncomputable def worst (k c n : ℕ) := sSup {l : ℕ | Forces k c n l}

theorem bound {k c n l : ℕ} (hk : 0 < k) (h : Forces k c n l) : l ≤ n := by
  obtain ⟨A,rfl,ha⟩ := h
  simpa [cost] using ha A (hitsRichRectangles_self hk A)

theorem attained {k c n : ℕ} (hk : 0 < k) : Forces k c n (worst k c n) := by
  have nonempty : ({l | Forces k c n l} : Set ℕ).Nonempty := ⟨0,free _ _ _⟩
  exact nonempty.csSup_mem ((Set.finite_Iic n).subset fun _ hl => bound hk hl)

theorem le_worst {k c n l : ℕ} (hk : 0 < k) (h : Forces k c n l) : l ≤ worst k c n :=
  le_csSup ⟨n,fun _ hl => bound hk hl⟩ h

theorem superadd {k : ℕ} (hk : 0 < k) (c m n : ℕ) :
    worst k c m + worst k c n ≤ worst k c (m+n) :=
  le_worst hk (combine (attained hk) (attained hk))

/-- The exact finite coefficient. -/
noncomputable def density (k c : ℕ) : ℝ :=
  sSup ((fun n : ℕ => (worst k c n : ℝ) / n) '' Set.Ici 1)

theorem ratio_le_one {k : ℕ} (hk : 0 < k) (c n : ℕ) : (worst k c n : ℝ)/n ≤ 1 := by
  rcases n.eq_zero_or_pos with rfl|hn
  · simp
  · apply (div_le_iff₀ (by exact_mod_cast hn : 0 < (n:ℝ))).mpr
    simpa using (show (worst k c n : ℝ) ≤ n by exact_mod_cast bound hk (attained hk))

theorem ratio_le {k : ℕ} (hk : 0 < k) (c : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (worst k c n : ℝ) / n ≤ density k c := by
  unfold density
  refine le_csSup ?_ (Set.mem_image_of_mem _ hn)
  exact ⟨1,by rintro _ ⟨m,_,rfl⟩; exact ratio_le_one hk c m⟩

/-- Fekete's lemma upgrades the finite-seed supremum to an all-size limit. -/
theorem limit {k : ℕ} (hk : 0 < k) (c : ℕ) :
    Tendsto (fun n : ℕ => (worst k c n : ℝ)/n) atTop (𝓝 (density k c)) := by
  let u (n : ℕ) : ℝ := -(worst k c n : ℝ)
  have s : Subadditive u := by
    intro m n
    have h := superadd hk c m n
    dsimp [u]
    exact_mod_cast (show -(worst k c (m+n):ℤ) ≤ -(worst k c m:ℤ) + -(worst k c n:ℤ) by
      omega)
  have below : BddBelow (Set.range fun n : ℕ => u n / n) := by
    refine ⟨-1,?_⟩
    rintro _ ⟨n,rfl⟩
    simpa [u,neg_div] using neg_le_neg (ratio_le_one hk c n)
  have eq : -s.lim = density k c := by
    apply le_antisymm
    · apply neg_le.mp
      rw [Subadditive.lim]
      apply le_csInf (Set.nonempty_Ici.image _)
      rintro _ ⟨n,hn,rfl⟩
      simpa [u,neg_div] using neg_le_neg (ratio_le hk c hn)
    · unfold density
      apply csSup_le (Set.nonempty_Ici.image _)
      rintro _ ⟨n,hn,rfl⟩
      have hn₁ : 1 ≤ n := hn
      have h := s.lim_le_div below (show n ≠ 0 by omega)
      simpa [u,neg_div] using neg_le_neg h
  rw [←eq]
  simpa [u,neg_div] using (s.tendsto_lim below).neg

end Green76WeightedNetLimit

#print axioms Green76WeightedNetLimit.worst
#print axioms Green76WeightedNetLimit.bound
#print axioms Green76WeightedNetLimit.attained
#print axioms Green76WeightedNetLimit.le_worst
#print axioms Green76WeightedNetLimit.superadd
#print axioms Green76WeightedNetLimit.density
#print axioms Green76WeightedNetLimit.ratio_le_one
#print axioms Green76WeightedNetLimit.ratio_le
#print axioms Green76WeightedNetLimit.limit
