import Green51TwentyOrbitClassification

/-! # Affine frames in twenty-point extremizers -/

open Finset Green50Downsets Green50Sharp Green51SimplexSection Green51TenDimensions
open Green51TwentyOrbitClassification (SameOrbit)
open scoped Classical Pointwise
namespace Green51FrameGrowth
local notation "F" => ZMod 2
local notation "V" => Cube 12

def vertex : Fin 13 → V := Fin.cases 0 (fun i => Pi.single i 1)
def frame : Finset V := univ.image vertex

private theorem frame_ker : (augmented vertex).ker = ⊥ := by
  apply LinearMap.ker_eq_bot'.mpr
  intro z hz
  have tail (j : Fin 12) : z j.succ = 0 := by
    have h := congrArg (fun u:F×V => u.2 j) hz
    change (∑ i, z i • ((1:F),vertex i)).2 j = 0 at h
    rw [Fin.sum_univ_succ] at h
    simpa [Prod.snd_sum,vertex,Finset.sum_apply,Pi.single_apply,
      mul_ite] using h
  have first := congrArg Prod.fst hz
  change (∑ i, z i • ((1:F),vertex i)).1 = 0 at first
  have zero : z 0 = 0 := by simpa [Prod.fst_sum,Fin.sum_univ_succ,tail] using first
  exact funext (Fin.cases zero tail)

theorem frame_card : frame.card=13 := by decide +kernel

/-- Any set whose augmented columns span has an affine image containing the
origin and all twelve coordinate vectors. -/
theorem normalize (A : Finset V)
    (span : Submodule.span F ((fun x:V => ((1:F),x)) '' (A:Set V))=⊤) :
    ∃ B, SameOrbit A B ∧ frame⊆B := by
  classical
  let col (x : V) := ((1:F),x)
  obtain ⟨S,sub,spans,ind⟩ := exists_linearIndependent F (col '' (A:Set V))
  let : Fintype S := Fintype.ofFinite S
  have top : Submodule.span F (Set.range (fun x:S => x.val)) = ⊤ := by
    simpa [col] using spans.trans span
  let basis := Module.Basis.mk ind (show ⊤ ≤ Submodule.span F (Set.range (fun x:S => x.val)) from top.ge)
  have size : Fintype.card S=13 := by
    rw [←Module.finrank_eq_card_basis basis]
    simp [Module.finrank_prod,Cube]
  let e := (Fintype.equivFinOfCardEq size).symm
  let a : Fin 13 → V := fun i => (e i).val.2
  have sites (i : Fin 13) : a i∈A ∧ ((1:F),a i)=(e i).val := by
    obtain ⟨x,hx,eq⟩ := sub (e i).property
    have h : a i=x := congrArg Prod.snd eq.symm
    exact ⟨h ▸ hx,h ▸ eq⟩
  have lin : LinearIndependent F (fun i => ((1:F),a i)) := by
    have same : (fun i => ((1:F),a i)) = (fun x:S => x.val) ∘ e := funext (fun i => (sites i).2)
    rw [same]
    exact ind.comp e e.injective
  have ker : (augmented a).ker=⊥ := LinearMap.ker_eq_bot.mpr
    (linearIndependent_iff_injective_fintypeLinearCombination.mp lin)
  obtain ⟨g,t,h⟩ := affine_of_relations (0:Fin 13) a vertex (ker.trans frame_ker.symm)
  refine ⟨_,⟨g,t,rfl⟩,?_⟩
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact mem_image.mpr ⟨a i,(sites i).1,h i⟩

end Green51FrameGrowth
#print axioms Green51FrameGrowth.frame_card
#print axioms Green51FrameGrowth.normalize
