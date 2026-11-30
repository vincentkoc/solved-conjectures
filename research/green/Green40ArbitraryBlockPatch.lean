import Green40RegularCoverHoles
import FormalConjectures.GreensOpenProblems.«40»

/-! # Repairing a partial binary cover with a shorter covering code

This is the two-block construction of Krivelevich, Sudakov and Vu in the
form used for Theorem 1.1 of Shapiro, arXiv:2605.19094.
-/

open Finset Green40 Green40RegularCoverHoles
open scoped Classical Pointwise

namespace Green40ArbitraryBlockPatch

theorem covering_iff {n R : ℕ} {A : Finset (𝔽₂ n)} :
    IsCoveringFinset n R A ↔ ∀ z, ∃ a ∈ A, hammingNorm (z-a) ≤ R := by
  constructor
  · intro h z
    obtain ⟨a, ha, b, hb, eq⟩ := Finset.mem_add.mp (h ▸ mem_univ z : z ∈ A+hammingBallFinset n R)
    refine ⟨a, ha, ?_⟩
    rw [← eq, add_sub_cancel_left]
    exact (mem_filter.mp hb).2
  · intro h
    apply Finset.eq_univ_of_forall
    intro z
    obtain ⟨a, ha, hz⟩ := h z
    exact Finset.mem_add.mpr ⟨a,ha,z-a,mem_filter.mpr ⟨mem_univ _,hz⟩,by abel⟩

theorem append_weight {s t : ℕ} (a : 𝔽₂ s) (b : 𝔽₂ t) :
    hammingNorm (Fin.append a b) = hammingNorm a + hammingNorm b := by
  simp only [hammingNorm, Finset.card_filter]
  rw [Fin.sum_univ_add]
  simp

private theorem append_sub {s t : ℕ} (a c : 𝔽₂ s) (b d : 𝔽₂ t) :
    Fin.append a b - Fin.append c d = Fin.append (a-c) (b-d) := by
  funext i
  refine Fin.addCases ?_ ?_ i <;> intro j <;> simp

noncomputable def centres {s : ℕ} (R : ℕ) (x : 𝔽₂ s) :=
  (hammingBallFinset s R).map (Equiv.subLeft x).toEmbedding

private theorem mem_centres {s R : ℕ} {x c : 𝔽₂ s} :
    c ∈ centres R x ↔ hammingNorm (x-c) ≤ R := by
  constructor
  · rintro h
    obtain ⟨z,hz,rfl⟩ := mem_map.mp h
    simpa [Equiv.subLeft_apply] using (mem_filter.mp hz).2
  · intro h
    exact mem_map.mpr ⟨x-c,mem_filter.mpr ⟨mem_univ _,h⟩,by simp⟩

theorem block_patch {s t R : ℕ} (X : Finset (𝔽₂ s)) {B : Finset (𝔽₂ t)}
    (hB : IsCoveringFinset t R B) :
    ∃ A : Finset (𝔽₂ (s+t)), IsCoveringFinset (s+t) R A ∧ A.card ≤
      X.card*2^t + (missed (centres R) X).card * B.card := by
  classical
  let E := Fin.appendEquiv (α := ZMod 2) s t
  let U := missed (centres R) X
  let T := X ×ˢ (univ : Finset (𝔽₂ t)) ∪ U ×ˢ B
  refine ⟨T.map E.toEmbedding,covering_iff.mpr ?_,?_⟩
  · intro w
    obtain ⟨⟨a,b⟩,rfl⟩ := E.surjective w
    by_cases h : ∃ c ∈ X, hammingNorm (a-c) ≤ R
    · obtain ⟨c,hc,near⟩ := h
      refine ⟨E (c,b),mem_map.mpr ⟨(c,b),mem_union_left _ (mem_product.mpr ⟨hc,mem_univ _⟩),rfl⟩,?_⟩
      change hammingNorm (Fin.append a b - Fin.append c b) ≤ R
      simpa [append_sub,append_weight] using near
    · have ha : a ∈ U := mem_missed.mpr (Finset.disjoint_left.mpr
          (fun _ hc hn => h ⟨_,hc,mem_centres.mp hn⟩))
      obtain ⟨d,hd,near⟩ := covering_iff.mp hB b
      refine ⟨E (a,d),mem_map.mpr ⟨(a,d),mem_union_right _ (mem_product.mpr ⟨ha,hd⟩),rfl⟩,?_⟩
      change hammingNorm (Fin.append a b - Fin.append a d) ≤ R
      simpa [append_sub,append_weight] using near
  · rw [card_map]
    simpa [T,U,Fintype.card_fun,ZMod.card] using (card_union_le (X ×ˢ (univ : Finset (𝔽₂ t))) (U ×ˢ B))

#print axioms covering_iff
#print axioms append_weight
#print axioms block_patch

end Green40ArbitraryBlockPatch
