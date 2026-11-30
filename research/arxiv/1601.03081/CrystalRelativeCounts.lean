import CrystalExceptionalCover

/-! Counts on the original crystals and on failures of unordered component uniqueness. -/

open Finset

namespace Arxiv.«1601.03081».CrystalFrequency

def UniqueAt (n : ℕ) : Prop := ∀ a b c d, IsCrystalWithComponents n a b →
  IsCrystalWithComponents n c d → ({a,b} : Finset ℕ) = {c,d}

noncomputable def crystals (N : ℕ) : Finset ℕ := by
  classical
  exact (range (N+1)).filter (fun n => ∃ a b, IsCrystalWithComponents n a b)

noncomputable def exceptions (N : ℕ) : Finset ℕ := by
  classical
  exact (crystals N).filter fun n => ¬ UniqueAt n

private theorem swapped {n a b : ℕ} (h : IsCrystalWithComponents n a b) :
    IsCrystalWithComponents n b a := by
  rw [isCrystalWithComponents_iff_sum_sq_dvd] at h ⊢
  rcases h with ⟨o, a1, b1, e, dvd⟩
  exact ⟨o,b1,a1, e.trans (Nat.mul_comm ..), by simpa [Nat.add_comm, Nat.mul_comm] using dvd⟩

private theorem canonical_pair {N n a b : ℕ} (h : IsCrystalWithComponents n a b)
    (hn : n ≤ N) (out : n ∉ cover N) :
    ∃ u, n = cubic u ∧ ({a,b} : Finset ℕ) = {firstA u, firstB u} := by
  rcases le_total a b with le | le
  · obtain ⟨u, rfl, rfl⟩ := (covered_or_cubic h le hn).resolve_left out
    exact ⟨u,h.2.2.2.1,rfl⟩
  · obtain ⟨u, rfl, rfl⟩ := (covered_or_cubic (swapped h) le hn).resolve_left out
    exact ⟨u,(swapped h).2.2.2.1,Finset.pair_comm ..⟩

theorem exception_le_cover (N : ℕ) : (exceptions N).card ≤ (cover N).card := by
  classical
  apply card_le_card
  intro n hn
  obtain ⟨hc, bad⟩ := mem_filter.mp hn
  have nN : n ≤ N := by have := mem_range.mp (mem_filter.mp hc).1; omega
  by_contra out
  apply bad
  intro a b c d h1 h2
  obtain ⟨u, e, p⟩ := canonical_pair h1 nN out
  obtain ⟨v, f, r⟩ := canonical_pair h2 nN out
  have eq := cubic_strict.injective (e.symm.trans f)
  subst v
  exact p.trans r.symm

theorem exception_bound (N : ℕ) : (exceptions N).card ≤
    50 + (cut 4 N+1) + (cut 5 N+1)*(Nat.log 2 N+1) :=
  (exception_le_cover N).trans (cover_card N)

private theorem cut_pow (e N : ℕ) (he : 0 < e) : (cut e N)^e ≤ N := by
  have h := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) ((e : ℝ)⁻¹))
  have t := (Real.le_rpow_inv_iff_of_pos (Nat.cast_nonneg (cut e N)) (Nat.cast_nonneg N)
    (by exact_mod_cast he : 0 < (e : ℝ))).mp h
  rw [Real.rpow_natCast] at t
  exact_mod_cast t

theorem crystal_lower (N : ℕ) : cut 3 (N/35) ≤ (crystals N).card := by
  classical
  let U := range (cut 3 (N/35))
  have sub : U.image cubic ⊆ crystals N := by
    intro n hn
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hn
    have le : u+1 ≤ cut 3 (N/35) := mem_range.mp hu
    have p := (Nat.pow_le_pow_left le 3).trans (cut_pow 3 (N/35) (by decide))
    have bd : cubic u ≤ N := (cubic_upper u).trans ((Nat.mul_le_mul_left 35 p).trans
      (Nat.mul_div_le N 35))
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),firstA u,firstB u,cubic_crystal u⟩
  simpa [U,card_image_of_injective _ cubic_strict.injective] using card_le_card sub

theorem next_cubic (N : ℕ) : N < cubic (crystals N).card := by
  classical
  by_contra! h
  let M := (crystals N).card
  have sub : (range (M+1)).image cubic ⊆ crystals N := by
    intro n hn
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hn
    have hle : u ≤ M := by have := mem_range.mp hu; omega
    exact mem_filter.mpr ⟨mem_range.mpr (by have := (cubic_strict.monotone hle).trans h; omega),
      firstA u, firstB u, cubic_crystal u⟩
  have impossible := card_le_card sub
  rw [card_image_of_injective _ cubic_strict.injective, card_range] at impossible
  change M+1 ≤ M at impossible
  omega

theorem crystal_upper (N : ℕ) : (crystals N).card ≤ cut 3 (N/4) + 1 + (cover N).card := by
  classical
  let U := (range (cut 3 (N/4)+1)).image cubic
  have sub : crystals N ⊆ U ∪ cover N := by
    intro n hn
    obtain ⟨le, a, b, h⟩ := mem_filter.mp hn
    have le' : n ≤ N := by have := mem_range.mp le; omega
    by_cases sm : n ∈ cover N
    · exact mem_union_right _ sm
    obtain ⟨u, rfl, _⟩ := canonical_pair h le' sm
    have lb : 4*u^3 ≤ cubic u := by dsimp [cubic,firstA,firstB]; nlinarith
    have hcut := le_cut (by decide : 0 < 3) (show u^3 ≤ N/4 by omega)
    exact mem_union_left _ (mem_image.mpr ⟨u,mem_range.mpr (by omega),rfl⟩)
  have k := (card_le_card sub).trans (card_union_le ..)
  simpa [U, card_image_of_injective _ cubic_strict.injective] using k

theorem source_uniqueness : (type_of% @crystals_components_unique) = (∀ n, UniqueAt n) := rfl

#print axioms Arxiv.«1601.03081».CrystalFrequency.exception_le_cover
#print axioms Arxiv.«1601.03081».CrystalFrequency.exception_bound
#print axioms Arxiv.«1601.03081».CrystalFrequency.crystal_lower
#print axioms Arxiv.«1601.03081».CrystalFrequency.next_cubic
#print axioms Arxiv.«1601.03081».CrystalFrequency.crystal_upper
#print axioms Arxiv.«1601.03081».CrystalFrequency.source_uniqueness

end Arxiv.«1601.03081».CrystalFrequency
