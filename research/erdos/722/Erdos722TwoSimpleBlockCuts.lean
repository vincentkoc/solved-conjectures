import Erdos722CertifiedPointGroupSpectrum

/-! # Independent simple characters may always be placed on different base blocks -/
namespace Erdos722.PlaneSpectrum
open Equiv Finset FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions EditSpectrum
  IndexTwoMotions IndexFourMotions
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

private theorem block_pair_avoiding (hd : 3≤d) (x y : Cube d) (C : Block d) :
    ∃ B : Block d,B≠C ∧ x∈B.val ∧ y∈B.val := by
  obtain ⟨o,off⟩ := exterior hd C
  have large : 8≤(univ : Finset (Cube d)).card := by simpa [Cube] using Nat.pow_le_pow_right (by decide : 0<2) hd
  have three : ({x,y,o} : Finset (Cube d)).card≤3 :=
    (card_insert_le ..).trans (Nat.succ_le_succ ((card_insert_le ..).trans (by simp)))
  obtain ⟨U,sub,_,sz⟩ := exists_subsuperset_card_eq (subset_univ ({x,y,o} : Finset (Cube d))) three (by omega)
  obtain ⟨D,⟨inside,fit⟩,_⟩ := (cubeRule d).isBlockDesign.2 U sz
  let B : Block d := ⟨D,inside⟩
  have mem : o∈B.val := fit (sub (by simp))
  exact ⟨B,fun eq => off (eq ▸ mem),fit (sub (by simp)),fit (sub (by simp))⟩

theorem place_simple (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d))
    {m : Datum d} (nz : m≠0) (simple : Simple m) (avoid : Block d) :
    ∃ B : Block d,B≠avoid ∧ ∃ ψ : Word →+ ZMod 2,BlindLine ψ ∧ ψ.comp (restriction B)=form m := by
  obtain ⟨c,_,S,_,rfl⟩ := simple_mono nz simple
  obtain ⟨x,extra,pair⟩ := mono_pair c S
  obtain ⟨B,diff,hx,hz⟩ := block_pair_avoiding hd x 0 avoid
  let j := (siteOrder d B).symm ⟨x,hx⟩
  let k := (siteOrder d B).symm ⟨0,hz⟩
  have ej : (siteOrder d B j).val=x := congrArg Subtype.val ((siteOrder d B).apply_symm_apply ⟨x,hx⟩)
  have ek : (siteOrder d B k).val=0 := congrArg Subtype.val ((siteOrder d B).apply_symm_apply ⟨0,hz⟩)
  obtain ⟨w,wn,cw⟩ := (by decide +kernel : ∀ c : Fibre,∃ w : Fibre,w≠0 ∧ dot c w=0) c
  refine ⟨B,diff,pairCharacter c j k extra,⟨w,wn,pair_character_line c w cw j k extra⟩,?_⟩
  ext v
  rw [pair]
  cases extra <;> simp [pairCharacter,pairAt,block_coordinates hd g u,ej,ek]

theorem two_simple_reached (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d))
    {m n : Datum d} (mn : (m,n)∈masks d) (sm : Simple m) (sn : Simple n) :
    jointCut g (twoForms (m,n))∈reached hd (cosets g u) := by
  obtain ⟨C,_,_,_⟩ := block_pair_outside hd 0 0
  obtain ⟨m0,n0,_⟩ := (masks_spec _).mp mn
  obtain ⟨B,_,ψ,bψ,eq⟩ := place_simple hd g u m0 sm C
  obtain ⟨D,ne,χ,bχ,eq'⟩ := place_simple hd g u n0 sn B
  apply (reachable_iff_certificate hd g u _ ((forms_onto _).mpr mn)).mpr
  refine Or.inr ⟨B,D,ne.symm,ψ,χ,bψ,bχ,fun x => ?_⟩
  change (form m x,form n x)=(0,0) ↔ _ ∧ _
  rw [←eq,←eq']
  exact Prod.ext_iff

#print axioms place_simple
#print axioms two_simple_reached
end
end Erdos722.PlaneSpectrum
