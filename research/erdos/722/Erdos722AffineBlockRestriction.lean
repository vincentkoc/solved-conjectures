import Erdos722GraphPeriodTransport

/-! # Surjective restriction of maximal-centre coordinates to the three inputs of a block -/
namespace Erdos722.IndexTwoMotions
open Equiv Finset QuadCompletion QuadSwitch FourPoint LatinFillings PathTransport MaximalMotions EditSpectrum
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

abbrev Datum (d : ℕ) := Option (Fin d) → Fibre

def field (g : Gauge d) : Datum d →+ (Cube d → Fibre) where
  toFun v x := g x (MaximalMotions.interpolate v x)
  map_zero' := by funext x; simp [MaximalMotions.interpolate]
  map_add' v w := by funext x; simp [MaximalMotions.interpolate,smul_add,sum_add_distrib]

theorem field_injective (g : Gauge d) : Function.Injective (field g) := by
  intro v w eq
  funext i
  have h := (g (mark i)).injective (congrFun eq (mark i))
  simpa only [interpolate_mark] using h

theorem field_range (g : Gauge d) (u : BlockOffsets (cubeRule d)) (hd : 3≤d) (t : Cube d → Fibre) :
    t∈motionGroup hd (cosets g u) ↔ ∃ v,field g v=t := by
  rw [mem_motionGroup,coset_motions]
  constructor
  · rintro ⟨f,hf,e⟩
    refine ⟨fun i => f (mark i),funext fun x => ?_⟩
    change g x (MaximalMotions.interpolate _ x)=_
    rw [interpolate_unique f hf,e x]
  · rintro ⟨v,rfl⟩
    exact ⟨_,interpolate_affine v,fun _ => rfl⟩

def restriction (B : Block d) : Datum d →+ Word where
  toFun v j := MaximalMotions.interpolate v (siteOrder d B j.castSucc).val
  map_zero' := by funext j; simp [MaximalMotions.interpolate]
  map_add' v w := by funext j; simp [MaximalMotions.interpolate,smul_add,sum_add_distrib]

theorem read_field (g : Gauge d) (B : Block d) (v : Datum d) :
    inputs (readBlock g B (field g v))=restriction B v :=
  funext fun j => (g (siteOrder d B j.castSucc).val).symm_apply_apply _

theorem restriction_onto (B : Block d) : Function.Surjective (restriction B) := by
  intro w
  let x (i : Fin 3) := (siteOrder d B i.castSucc).val
  have inj : Function.Injective x := Subtype.val_injective.comp ((siteOrder d B).injective.comp (Fin.castSucc_injective 3))
  obtain ⟨f,hf,h₀,h₁,h₂⟩ := affine_three_sites
    (inj.ne (by decide : (0:Fin 3)≠1)) (inj.ne (by decide : (0:Fin 3)≠2))
    (inj.ne (by decide : (1:Fin 3)≠2)) (w 0) (w 1) (w 2)
  refine ⟨fun i => f (mark i),funext fun j => ?_⟩
  change MaximalMotions.interpolate (fun i => f (mark i)) (x j)=w j
  rw [interpolate_unique f hf]
  fin_cases j <;> assumption

theorem field_preserves (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) (b : AllFillings d)
    (v : Datum d) : field g v∈motionGroup hd b ↔ ∀ B,Period (gaugePull g B (b B)) (restriction B v) := by
  have center := (field_range g u hd _).mpr ⟨v,rfl⟩
  simp only [mem_motionGroup,preserves_iff_local]
  exact forall_congr' fun B => (fixed_gauge_pull ..).trans
    ((fixed_period (read_sum_zero center B) _).trans (by rw [read_field]))

theorem restrict_axis (B : Block d) (i : Option (Fin d)) (w : Fibre) (j : Fin 3) :
    restriction B (Pi.single i w) j=0 ∨ restriction B (Pi.single i w) j=w := by
  let x := (siteOrder d B j.castSucc).val
  have entry : restriction B (Pi.single i w) j=bit i x • w := by
    change (∑ k,bit k x • Pi.single (M:=fun _ => Fibre) i w k)=_
    rw [sum_eq_single i]
    · simp
    · intro k _ ne;simp [Pi.single,Function.update_of_ne ne]
    · simp
  rw [entry]
  rcases (show ∀ a : ZMod 2,a=0 ∨ a=1 by decide) (bit i x) with e|e <;> simp [e]

#print axioms field_range
#print axioms restriction_onto
#print axioms field_preserves
#print axioms restrict_axis
end
end Erdos722.IndexTwoMotions
