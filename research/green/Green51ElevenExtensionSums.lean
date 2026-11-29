import Green51ElevenAffineTest

/-! # One-point extensions and odd subset sums in the binary eleven-cube -/

open Finset Green50Downsets Green51TenDimensions Green51PerfectColumns
open scoped Classical
namespace Green51SixteenSites
local notation "F" => ZMod 2
local notation "V" => Cube 11

def sums (A : Finset V) (j : ℕ) := (A.powersetCard j).image syndrome

noncomputable def extensions (A : Finset V) := univ.filter (fun x : V => x∉A ∧ ¬∃p,FlatAt (insert x A) p)

private theorem forbidden {A : Finset V} (large : 5≤A.card) : (∃p,FlatAt A p) ↔
    ∃S⊆A,(S.card=4 ∨ S.card=6 ∨ S.card=16) ∧ syndrome S=0 := by
  rw [Green51AffineRankTest.affine_iff A large]
  constructor
  · rintro (⟨S,h,c,z⟩|⟨S,h,c,z,_⟩)
    · exact ⟨S,h,c.elim Or.inl (fun f => Or.inr (Or.inl f)),z⟩
    · exact ⟨S,h,Or.inr (Or.inr c),z⟩
  · rintro ⟨S,h,c,z⟩
    rcases c with f|f|f
    · exact Or.inl ⟨S,h,Or.inl f,z⟩
    · exact Or.inl ⟨S,h,Or.inr f,z⟩
    · exact Or.inr ⟨S,h,f,z,by simpa [Cube] using Submodule.finrank_le (Green51PairedTypes.directions S)⟩

theorem extension_iff {A : Finset V} (large : 5≤A.card) (safe : ¬∃p,FlatAt A p) (x : V) :
    x∈extensions A ↔ x∉A ∧ x∉sums A 3 ∧ x∉sums A 5 ∧ x∉sums A 15 := by
  classical
  simp only [extensions,mem_filter,mem_univ,true_and]
  apply and_congr_right
  intro fresh
  have enough := large.trans (card_le_card (subset_insert x A))
  rw [forbidden enough]
  have clash (j) (sizes : j=3 ∨ j=5 ∨ j=15) (hit : x∈sums A j) :
      ∃S⊆insert x A,(S.card=4 ∨ S.card=6 ∨ S.card=16) ∧ syndrome S=0 := by
    obtain ⟨S,mem,eq⟩ := mem_image.mp hit
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp mem
    have out : x∉S := fun h => fresh (sub h)
    refine ⟨insert x S,insert_subset_insert x sub,?_,?_⟩
    · rw [card_insert_of_notMem out,sz];omega
    · change (∑y∈insert x S,y)=0
      rw [sum_insert out,←eq]
      exact ZModModule.add_self _
  constructor
  · intro h
    exact ⟨fun v => h (clash 3 (by decide) v),fun v => h (clash 5 (by decide) v),
      fun v => h (clash 15 (by decide) v)⟩
  · rintro ⟨n₃,n₅,n₁₅⟩ ⟨S,h,c,z⟩
    have mem : x∈S := by
      by_contra out
      apply safe
      exact (forbidden large).mpr ⟨S,fun y hy => (mem_insert.mp (h hy)).resolve_left (fun e => out (e ▸ hy)),c,z⟩
    let T := S.erase x
    have sub : T⊆A := fun y hy => (mem_insert.mp (h (mem_erase.mp hy).2)).resolve_left (mem_erase.mp hy).1
    have count : T.card+1=S.card := card_erase_add_one mem
    have eq : syndrome T=x := by
      have zz := S.add_sum_erase id mem
      change x+syndrome T=syndrome S at zz
      rw [z] at zz
      exact add_left_cancel (zz.trans (ZModModule.add_self x).symm)
    have hit : x∈sums A T.card := mem_image.mpr ⟨T,mem_powersetCard.mpr ⟨sub,rfl⟩,eq⟩
    rcases (show T.card=3 ∨ T.card=5 ∨ T.card=15 by omega) with t|t|t
    · exact n₃ (t ▸ hit)
    · exact n₅ (t ▸ hit)
    · exact n₁₅ (t ▸ hit)
end Green51SixteenSites
#print axioms Green51SixteenSites.extension_iff
