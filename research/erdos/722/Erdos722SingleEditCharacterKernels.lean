import Erdos722BinaryPointPairBlock

/-! # One transversal edit realizes any monochromatic binary character exactly -/
namespace Erdos722.IndexTwoMotions
open Equiv Finset QuadCompletion QuadSwitch FourPoint LatinFillings PathTransport MaximalMotions EditSpectrum RigidityDistance
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

theorem one_edit_kernel (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d))
    {m : Datum d} (nz : m≠0) (simple : Simple m) :
    ∃ b : AllFillings d,(changed (cosets g u) b).card=1 ∧
      ∀ t,t∈motionGroup hd b ↔ ∃ v,form m v=0 ∧ field g v=t := by
  obtain ⟨c,_,S,_,rfl⟩ := simple_mono nz simple
  obtain ⟨x,extra,pair⟩ := mono_pair c S
  obtain ⟨B,hx,hz,o,ho⟩ := block_pair_outside hd x 0
  let j := (siteOrder d B).symm ⟨x,hx⟩
  let k := (siteOrder d B).symm ⟨0,hz⟩
  have ej : (siteOrder d B j).val=x := congrArg Subtype.val ((siteOrder d B).apply_symm_apply ⟨x,hx⟩)
  have ek : (siteOrder d B k).val=0 := congrArg Subtype.val ((siteOrder d B).apply_symm_apply ⟨0,hz⟩)
  let ψ := pairCharacter c j k extra
  have agree (v : Datum d) : ψ (restriction B v)=form (monoMask c S) v := by
    rw [pair]
    cases extra <;> simp [ψ,pairCharacter,pairAt,block_coordinates hd g u,ej,ek]
  obtain ⟨w,nw,cw⟩ := (show ∀ a : Fibre,∃ w : Fibre,w≠0 ∧ dot a w=0 by decide +kernel) c
  obtain ⟨q,fixed⟩ := realize_character nw ψ (pair_character_line c w cw j k extra)
  let b := EditSpectrum.interpolate g u {B} (fun _ => q)
  have clear : ∀ D∈({B} : Finset (Block d)),o∉D.val := by simpa only [mem_singleton,forall_eq] using ho
  have filter (t : Cube d → Fibre) : t∈motionGroup hd b ↔
      t∈motionGroup hd (cosets g u) ∧ fixedBy (readBlock g B t) q := by
    simpa only [b,mem_singleton,forall_eq] using interpolated_motions (hd:=hd) g u {B} o clear (fun _ => q) t
  have test (v : Datum d) : fixedBy (readBlock g B (field g v)) q ↔ form (monoMask c S) v=0 := by
    have center := (field_range g u hd _).mpr ⟨v,rfl⟩
    rw [fixed_period (read_sum_zero center B),read_field,fixed,agree]
  have cut (t : Cube d → Fibre) : t∈motionGroup hd b ↔
      ∃ v,form (monoMask c S) v=0 ∧ field g v=t := by
    rw [filter,field_range]
    constructor
    · rintro ⟨⟨v,rfl⟩,ok⟩
      exact ⟨v,(test v).mp ok,rfl⟩
    · rintro ⟨v,h,rfl⟩
      exact ⟨⟨v,rfl⟩,(test _).mpr h⟩
  refine ⟨b,?_,cut⟩
  have le := card_le_card (changed_interpolate g u {B} (fun _ => q))
  change (changed (cosets g u) b).card≤({B} : Finset _).card at le
  rw [card_singleton] at le
  have diff : b≠cosets g u := by
    intro same
    obtain ⟨v,off⟩ := form_active nz
    obtain ⟨v',on,eq⟩ := (cut (field g v)).mp (same ▸ (field_range g u hd _).mpr ⟨v,rfl⟩)
    exact off ((field_injective g eq) ▸ on)
  have pos : (changed (cosets g u) b).Nonempty := by
    by_contra! no
    apply diff
    funext D
    by_contra ne
    have h := mem_changed.mpr (Ne.symm ne)
    simp only [no,notMem_empty] at h
  have := card_pos.mpr pos
  omega

#print axioms one_edit_kernel
end
end Erdos722.IndexTwoMotions
