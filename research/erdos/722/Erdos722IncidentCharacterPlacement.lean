import Erdos722TwoSimpleBlockCuts
import Erdos722RestrictedSimpleCharacters

/-! # Placing two affine characters on prescribed incident blocks -/
namespace Erdos722.EditRadius
open Equiv Finset FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions EditSpectrum
  IndexTwoMotions IndexFourMotions PlaneSpectrum
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

theorem origin_block (hd : 3≤d) (x y : Cube d) :
    ∃ B : Block d,0∈B.val ∧ x∈B.val ∧ y∈B.val := by
  have large : 8≤(univ : Finset (Cube d)).card := by simpa [Cube] using Nat.pow_le_pow_right (by decide : 0<2) hd
  have three : ({0,x,y} : Finset (Cube d)).card≤3 :=
    (card_insert_le ..).trans (Nat.succ_le_succ ((card_insert_le ..).trans (by simp)))
  obtain ⟨U,sub,_,sz⟩ := exists_subsuperset_card_eq (subset_univ ({0,x,y} : Finset (Cube d))) three (by omega)
  obtain ⟨D,⟨inside,fit⟩,_⟩ := (cubeRule d).isBlockDesign.2 U sz
  exact ⟨⟨D,inside⟩,fit (sub (by simp)),fit (sub (by simp)),fit (sub (by simp))⟩

theorem simple_at_site (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) {m : Datum d}
    (nz : m≠0) (simple : Simple m) : ∃ x : Cube d,∀ B : Block d,0∈B.val → x∈B.val →
    ∃ ψ : Word →+ ZMod 2,BlindLine ψ ∧ ψ.comp (restriction B)=form m := by
  obtain ⟨c,_,S,_,rfl⟩ := simple_mono nz simple
  obtain ⟨x,extra,pair⟩ := mono_pair c S
  refine ⟨x,?_⟩
  intro B hz hx
  let j := (siteOrder d B).symm ⟨x,hx⟩
  let k := (siteOrder d B).symm ⟨0,hz⟩
  have ej : (siteOrder d B j).val=x := congrArg Subtype.val ((siteOrder d B).apply_symm_apply ⟨x,hx⟩)
  have ek : (siteOrder d B k).val=0 := congrArg Subtype.val ((siteOrder d B).apply_symm_apply ⟨0,hz⟩)
  obtain ⟨w,wn,cw⟩ := (by decide +kernel : ∀ c : Fibre,∃ w : Fibre,w≠0 ∧ dot c w=0) c
  refine ⟨pairCharacter c j k extra,⟨w,wn,pair_character_line c w cw j k extra⟩,?_⟩
  ext v
  rw [pair]
  cases extra <;> simp [pairCharacter,pairAt,block_coordinates hd g u,ej,ek]

theorem common_block (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d))
    {m n : Datum d} (mn : (m,n)∈masks d) (sm : Simple m) (sn : Simple n) :
    ∃ B : Block d,∃ a b : Word,pullMask B a=m ∧ pullMask B b=n := by
  obtain ⟨m0,n0,_⟩ := (masks_spec _).mp mn
  obtain ⟨x,atx⟩ := simple_at_site hd g u m0 sm
  obtain ⟨y,aty⟩ := simple_at_site hd g u n0 sn
  obtain ⟨B,z,hx,hy⟩ := origin_block hd x y
  obtain ⟨ψ,_,hψ⟩ := atx B z hx
  obtain ⟨χ,_,hχ⟩ := aty B z hy
  exact ⟨B,mask ψ,mask χ,form_injective (by rw [form_pull,form_mask,hψ]),
    form_injective (by rw [form_pull,form_mask,hχ])⟩

#print axioms origin_block
#print axioms simple_at_site
#print axioms common_block
end
end Erdos722.EditRadius
