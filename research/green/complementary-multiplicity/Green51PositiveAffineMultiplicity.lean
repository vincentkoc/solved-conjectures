import Green51ComplementaryMultiplicities
import Green51PopularFlatTransference

/-! # The first positive representation and Green’s ordinary extremal function -/

open scoped Pointwise

open Finset Green50Downsets Green51PopularLayers Module
open scoped Classical Pointwise
namespace Green51AffineMultiplicity

noncomputable def densityLevel (n k : ℕ) : ℝ := (k:ℝ)/(2:ℝ)^n

theorem density_size {n k : ℕ} (A : Finset (Cube n)) :
    densityLevel n k ≤ (A.dens:ℝ) ↔ k ≤ A.card := by
  rw [densityLevel,nnratCast_dens]
  simp only [Cube,Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow,Nat.cast_ofNat]
  rw [div_le_div_iff_of_pos_right (by positivity)]
  exact_mod_cast Iff.rfl

theorem realized_flat {n b : ℕ} (hb : b < n) (A : Finset (Cube n))
    (h : n ≤ maxCosetDim (ZMod 2) (Cube n) (↑(A+A):Set (Cube n))+b) :
    ∃ S : AffineSubspace (ZMod 2) (Cube n), (S:Set (Cube n)).Nonempty ∧
      n ≤ finrank (ZMod 2) S.direction+b ∧ ∀ z∈S, 0 < (representatives A z).card := by
  obtain ⟨S,sub,rank⟩ := Green51PopularBlockers.attaining_flat (A+A)
  have dim : n ≤ finrank (ZMod 2) S.direction+b := by rw [rank];exact h
  have live : (S:Set (Cube n)).Nonempty := by
    by_contra fail
    have bot : S=⊥ := by
      ext x
      simp only [AffineSubspace.notMem_bot,iff_false]
      exact fun hx => fail ⟨x,hx⟩
    rw [bot,AffineSubspace.direction_bot] at dim
    simp at dim
    omega
  exact ⟨S,live,dim,fun z hz => (one_pair A z).mpr (sub hz)⟩

theorem positive_iff {n k b : ℕ} (hk : k ≤ 2^n) (hb : b < n) :
    0 < capacity n k b ↔ n ≤ Green51.guaranteedMaxCosetDim n (densityLevel n k)+b := by
  constructor
  · intro pos
    have good := (iff_le (b:=b) (v:=1) hk).mpr pos
    have ne : ({maxCosetDim (ZMod 2) (Cube n) (↑(A+A):Set (Cube n)) | (A : Finset (Cube n)) (_ : (A.dens:ℝ) ≥ densityLevel n k)}:Set ℕ).Nonempty :=
      ⟨_,univ,(density_size univ).mpr (by simpa [Cube] using hk),rfl⟩
    suffices n-b ≤ Green51.guaranteedMaxCosetDim n (densityLevel n k) by omega
    apply le_csInf ne
    rintro d ⟨A,dense,rfl⟩
    obtain ⟨S,_,dim,rich⟩ := at_least good A ((density_size A).mp dense)
    have rank : finrank (ZMod 2) S.direction ≤ maxCosetDim (ZMod 2) (Cube n) (↑(A+A):Set (Cube n)) := by
      apply le_csSup
      · refine ⟨n,?_⟩
        rintro _ ⟨T,_,rfl⟩
        simpa [Cube] using Submodule.finrank_le T.direction
      · exact ⟨S,fun z hz => (one_pair A z).mp (rich z hz),rfl⟩
    omega
  · intro h
    apply (iff_le hk).mp
    intro A size
    have hmin : Green51.guaranteedMaxCosetDim n (densityLevel n k) ≤ maxCosetDim (ZMod 2) (Cube n) (↑(A+A):Set (Cube n)) :=
      Nat.sInf_le ⟨A,(density_size A).mpr size.ge,rfl⟩
    exact realized_flat hb A (h.trans (Nat.add_le_add_right hmin b))

end Green51AffineMultiplicity

#print axioms Green51AffineMultiplicity.densityLevel
#print axioms Green51AffineMultiplicity.density_size
#print axioms Green51AffineMultiplicity.realized_flat
#print axioms Green51AffineMultiplicity.positive_iff
