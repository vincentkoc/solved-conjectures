import Erdos722UnlabelledHoleFibers

/-! A common labelled ambient line for the binary overlarge systems. -/

namespace Erdos722.HoleGeometry
open Matrix OnePoint Finset
variable {K : Type*} [Field K] [DecidableEq K] [Fintype K] [CharP K 2]

/-- The exact overlarge-set incidence statement on a single labelled ambient
set. Each puncture has the canonical block-design predicate on Fin q, and
the q+1 embedded block families partition all ambient four-subsets. -/
def overlarge (q : ℕ) : Prop :=
  ∃ H : Fin (q+1) → Finset (Finset (Fin (q+1))),
    (∀ B, B.card = 4 ↔ ∃! t, B ∈ H t) ∧
    (∀ t B, B ∈ H t → t ∉ B) ∧
    ∀ t, ∃ (j : Fin q ↪ Fin (q+1)) (D : Finset (Finset (Fin q))),
      (∀ x, (∃ i, j i = x) ↔ x ≠ t) ∧ D.IsBlockDesign 3 4 ∧
      ∀ B, B ∈ D ↔ B.map j ∈ H t

theorem labelled_overlarge : overlarge (Fintype.card K) := by
  classical
  let q := Fintype.card K
  have card : Fintype.card (OnePoint K) = q+1 := Fintype.card_option
  let L := (Fintype.equivFinOfCardEq card).symm
  let H (t : Fin (q+1)) := univ.filter fun B : Finset (Fin (q+1)) ↦ centered (L t) (B.map L.toEmbedding)
  have memH (t) (B) : B ∈ H t ↔ centered (L t) (B.map L.toEmbedding) := by simp [H]
  refine ⟨H, ?_, ?_, ?_⟩
  · intro B
    constructor
    · intro hb
      obtain ⟨t,ht,hu⟩ := unique_hole finite_squares (B:=B.map L.toEmbedding) (by simpa using hb)
      refine ⟨L.symm t,(memH _ _).mpr (by simpa using ht),?_⟩
      intro z hz
      exact L.eq_symm_apply.mpr (hu (L z) ((memH z B).mp hz))
    · rintro ⟨t,ht,_⟩
      obtain ⟨g,_,h⟩ := (memH t B).mp ht
      simpa [move] using h.2.1
  · intro t B h ht
    exact center_omitted ((memH t B).mp h) ((mem_map' L.toEmbedding).mpr ht)
  · intro t
    obtain ⟨e,hd⟩ := (projective_partition (K:=K)).2 (L t)
    let j := (punctureLabel e).trans L.symm.toEmbedding
    refine ⟨j,holeFamily e,?_,hd,?_⟩
    · intro x
      constructor
      · rintro ⟨i,rfl⟩ h
        apply (e i).property
        exact (L.symm_apply_eq.mp h)
      · intro h
        have h' : L x ≠ L t := L.injective.ne h
        let y : {p : OnePoint K // p ≠ L t} := ⟨L x,h'⟩
        refine ⟨e.symm y,?_⟩
        change L.symm (e (e.symm y)).val = x
        rw [e.apply_symm_apply]
        exact L.symm_apply_apply x
    · intro B
      rw [mem_holeFamily, memH, Finset.map_map]
      have same : j.trans L.toEmbedding = punctureLabel e := by
        ext i
        exact L.apply_symm_apply _
      rw [same]

/-- A concrete infinite family of jointly partitioned complete systems. -/
theorem overlarge_two_pow (d : ℕ) (hd : 0 < d) : overlarge (2^d) := by
  classical
  let F := GaloisField 2 d
  let : Fintype F := Fintype.ofFinite F
  have hc : Fintype.card F = 2^d := (Nat.card_eq_fintype_card.symm).trans (GaloisField.card 2 d hd.ne')
  exact hc ▸ labelled_overlarge (K:=F)

theorem frequently_overlarge : ∃ᶠ q : ℕ in Filter.atTop, overlarge q := by
  apply Filter.frequently_atTop.mpr
  intro n
  exact ⟨2^(n+1), by have := Nat.lt_pow_self (n:=n+1) (by decide : 1<2); omega,
    overlarge_two_pow _ (by omega)⟩

#print axioms labelled_overlarge
#print axioms overlarge_two_pow
#print axioms frequently_overlarge
end Erdos722.HoleGeometry
