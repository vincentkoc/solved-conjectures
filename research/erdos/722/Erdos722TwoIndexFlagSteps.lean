import Erdos722InterpolatedAnchorMotions

/-! # Each step along the local flag cuts a full point group by index at most two -/
namespace Erdos722.EditSpectrum
open Equiv Finset QuadCompletion QuadSwitch FourPoint LatinFillings PathTransport MaximalMotions RigidityDistance
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

def flagged (g : Gauge d) (u : BlockOffsets (cubeRule d)) (S : Finset (Block d))
    (f : Block d → Fin 7) : AllFillings d := interpolate g u S fun B => flagCube (f B)

theorem full_flag (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) (S : Finset (Block d))
    (o : Cube d) (clear : ∀ B∈S,o∉B.val) :
    motionGroup hd (flagged g u S (fun _ => 6))=motionGroup hd (cosets g u) := by
  ext t
  rw [flagged,interpolated_motions g u S o clear]
  exact ⟨And.left,fun h => ⟨h,fun B _ => fixed_flag_top _ (read_sum_zero h B)⟩⟩

theorem empty_flag (g : Gauge d) (u : BlockOffsets (cubeRule d)) (S : Finset (Block d)) :
    flagged g u S (fun _ => 0)=replaceCosets g u S := rfl

theorem one_condition {hd : 3≤d} (g : Gauge d) (u : BlockOffsets (cubeRule d)) (S : Finset (Block d))
    (o : Cube d) (clear : ∀ B∈S,o∉B.val) {f h : Block d → Fin 7} {B : Block d} (mem : B∈S)
    (i : Fin 6) (low : f B=i.castSucc) (high : h B=i.succ) (same : ∀ C≠B,f C=h C) (t : Cube d → Fibre) :
    t∈motionGroup hd (flagged g u S f) ↔ t∈motionGroup hd (flagged g u S h) ∧ phaseHom i (readBlock g B t)=0 := by
  simp only [flagged,interpolated_motions g u S o clear]
  constructor
  · rintro ⟨orig,all⟩
    have bit := all B mem
    rw [low,fixed_flag_step i _ (read_sum_zero orig B)] at bit
    refine ⟨⟨orig,?_⟩,bit.2⟩
    intro C hc
    by_cases eq : C=B
    · subst C
      simpa only [high] using bit.1
    · rw [←same C eq]
      exact all C hc
  · rintro ⟨⟨orig,all⟩,zero⟩
    refine ⟨orig,?_⟩
    intro C hc
    by_cases eq : C=B
    · subst C
      rw [low,fixed_flag_step i _ (read_sum_zero orig B),←high]
      exact ⟨all B mem,zero⟩
    · rw [same C eq]
      exact all C hc

theorem index_step {hd : 3≤d} (g : Gauge d) (u : BlockOffsets (cubeRule d)) (S : Finset (Block d))
    (o : Cube d) (clear : ∀ B∈S,o∉B.val) {f h : Block d → Fin 7} {B : Block d} (mem : B∈S)
    (i : Fin 6) (low : f B=i.castSucc) (high : h B=i.succ) (same : ∀ C≠B,f C=h C) :
    ∃ m : ℕ, 1≤m ∧ m≤2 ∧
      Nat.card (motionGroup hd (flagged g u S h))=m*Nat.card (motionGroup hd (flagged g u S f)) := by
  let G := motionGroup hd (flagged g u S h)
  let L := motionGroup hd (flagged g u S f)
  let χ : G →+ ZMod 2 := ((phaseHom i).comp (readBlock g B)).comp G.subtype
  have law := one_condition (hd:=hd) g u S o clear mem i low high same
  let e : χ.ker ≃ L :=
    { toFun := fun x => ⟨x.val.val,(law _).mpr ⟨x.val.prop,x.prop⟩⟩
      invFun := fun x => ⟨⟨x.val,((law _).mp x.prop).1⟩,((law _).mp x.prop).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have bound := Nat.card_le_card_of_injective (fun a : χ.range => a.val) Subtype.val_injective
  have upper : Nat.card χ.range≤2 := by simpa only [Nat.card_zmod] using bound
  have split := χ.ker.card_eq_card_quotient_mul_card_addSubgroup
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange χ).toEquiv,Nat.card_congr e] at split
  exact ⟨Nat.card χ.range,Nat.card_pos,upper,split⟩

#print axioms full_flag
#print axioms empty_flag
#print axioms index_step
end
end Erdos722.EditSpectrum
