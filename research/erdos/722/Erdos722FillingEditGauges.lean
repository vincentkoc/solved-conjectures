import Erdos722ReplacedTransversalMotions

/-! # Changing transversal cubes around an arbitrary maximal motion frame -/
namespace Erdos722.RigidityDistance
open Equiv Finset QuadCompletion QuadSwitch FourPoint LatinFillings PathTransport MaximalMotions
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

private def chartCube (g : Symbol → Fibre ≃+ Fibre) (q : Quasigroup) : Quasigroup :=
  relabel q (fun j => symbols.permCongr (g j).toEquiv)

private theorem chart_accepts (g : Symbol → Fibre ≃+ Fibre) (q : Quasigroup) (v : Assignment) :
    accepts (chartCube g q) (fun j => g j (v j)) ↔ accepts q v := by
  simpa only [chartCube,accepts,Equiv.permCongr_apply,Equiv.symm_apply_apply,AddEquiv.toEquiv_eq_coe,
    AddEquiv.coe_toEquiv] using graph_relabel q (fun j => symbols.permCongr (g j).toEquiv)
      (fun j => symbols (v j))

private theorem chart_fixed (g : Symbol → Fibre ≃+ Fibre) (q : Quasigroup) (t : Assignment) :
    fixedBy t (chartCube g q) ↔ fixedBy (fun j => (g j).symm (t j)) q := by
  let v : Assignment := fun j => (g j).symm (t j)
  have add (x : Assignment) : (fun j => g j ((x+v) j))=(fun j => g j (x j))+t := by
    funext j
    simp only [v,Pi.add_apply,map_add,AddEquiv.apply_symm_apply]
  constructor
  · intro h x hx
    apply (chart_accepts g q (x+v)).mp
    rw [add]
    exact h _ ((chart_accepts g q x).mpr hx)
  · intro h y hy
    let x : Assignment := fun j => (g j).symm (y j)
    have back : (fun j => g j (x j))=y := funext fun j => (g j).apply_symm_apply _
    have ok := (chart_accepts g q x).mp (back.symm ▸ hy)
    have res := (chart_accepts g q (x+v)).mpr (h x ok)
    rwa [add,back] at res

def replaceCosets (g : Gauge d) (u : BlockOffsets (cubeRule d)) (S : Finset (cubeRule d).blocks) :
    AllFillings d := fun B => if B∈S then chartCube (fun j => g (siteOrder d B j).val) separatingCube
      else cosets g u B

theorem coset_changed_subset (g : Gauge d) (u : BlockOffsets (cubeRule d)) (S : Finset (cubeRule d).blocks) :
    changed (cosets g u) (replaceCosets g u S)⊆S := by
  intro B h
  by_contra outside
  exact (mem_changed.mp h) (by simp [replaceCosets,outside])

theorem coset_replacement_motion {hd : 3≤d} (g : Gauge d) (u : BlockOffsets (cubeRule d))
    (S : Finset (cubeRule d).blocks) (t : Cube d → Fibre) :
    t∈motionGroup hd (replaceCosets g u S) ↔ (fun x => (g x).symm (t x))∈motionGroup hd (replace S) := by
  rw [mem_motionGroup,mem_motionGroup,preserves_iff_local,preserves_iff_local]
  apply forall_congr'
  intro B
  by_cases h : B∈S
  · rw [replaceCosets,replace,if_pos h,if_pos h,chart_fixed]
    rfl
  · rw [replaceCosets,replace,if_neg h,if_neg h,fixed_coset,plain_fixed]
    rfl

#print axioms coset_changed_subset
#print axioms coset_replacement_motion
end
end Erdos722.RigidityDistance
