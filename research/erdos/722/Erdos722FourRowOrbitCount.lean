import Erdos722PlaneQuotientMasks
import Erdos722ForbiddenFrameCounts

/-! # The four-row condition is invariant under every change of binary quotient coordinates -/
namespace Erdos722.IndexFourMotions
open Equiv Finset FourPoint MaximalMotions IndexTwoMotions
open scoped Classical
noncomputable section
variable {d : ℕ}

def rowsOf (L : Datum d →+ Fibre) : Rows d :=
  let p := encode L
  ![fun i => (p.1 i).1,fun i => (p.2 i).1,fun i => (p.1 i).2,fun i => (p.2 i).2]

theorem recoordinate (L : Datum d →+ Fibre) : coordinatePair (rowsOf L)=L := by
  rw [←forms_encode L]
  have rep (p : Datum d × Datum d) : coordinatePair (rowsOf (twoForms p))=twoForms p := by
    apply AddMonoidHom.ext
    intro x
    simp only [rowsOf,encode_forms]
    simp [coordinatePair,readRows,twoForms,form,dot,sum_add_distrib]
  exact rep _

theorem independent_of_rows (m : Rows d) (h : IndependentRows (coordinatePair m)) :
    LinearIndependent (ZMod 2) m := by
  apply span_flip_eq_top_iff_linearIndependent.mp
  apply top_unique
  intro y _
  obtain ⟨z,eq⟩ := h ((y 0,y 1),(y 2,y 3))
  rw [read_pair] at eq
  have matchRows : readRows m z=y := by
    funext j
    fin_cases j
    · exact congrArg (fun x : Fibre×Fibre => x.1.1) eq
    · exact congrArg (fun x : Fibre×Fibre => x.1.2) eq
    · exact congrArg (fun x : Fibre×Fibre => x.2.1) eq
    · exact congrArg (fun x : Fibre×Fibre => x.2.2) eq
  rw [←matchRows]
  let U := Submodule.span (ZMod 2) (Set.range (flip m))
  have columns (i : Option (Fin d)) : flip m i∈U := Submodule.subset_span ⟨i,rfl⟩
  have e : readRows m z=∑ i,z i • flip m i := by
    funext j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    change (∑ i,m j i*z i)=∑ i,z i*m j i
    exact sum_congr rfl fun i _ => mul_comm (m j i) (z i)
  rw [e]
  exact U.sum_mem (fun i _ => U.smul_mem _ (columns i))

theorem twist_rows (s : Colour) (L : Datum d →+ Fibre) (h : IndependentRows L) :
    IndependentRows ((moveHom s).comp L) := by
  rintro ⟨u,w⟩
  obtain ⟨x,hx⟩ := move_surjective s u
  obtain ⟨y,hy⟩ := move_surjective s w
  obtain ⟨z,eq⟩ := h (x,y)
  refine ⟨z,Prod.ext ?_ ?_⟩
  · exact (congrArg (moveHom s) (congrArg Prod.fst eq)).trans hx
  · exact (congrArg (moveHom s) (congrArg Prod.snd eq)).trans hy

theorem frames_closed (m : Rows d) (hm : m∈frames d) (s : Colour) :
    ∃ n∈frames d,coordinatePair n=(moveHom s).comp (coordinatePair m) := by
  let L := (moveHom s).comp (coordinatePair m)
  refine ⟨rowsOf L,mem_filter.mpr ⟨mem_univ _,independent_of_rows _ ?_⟩,recoordinate L⟩
  rw [recoordinate]
  exact twist_rows s _ (rows_realized (mem_filter.mp hm).2)

theorem forbidden_exact (hd : 3≤d) (g : Gauge d) :
    6*(forbiddenFamily g).card=(2^(d+1)-1)*(2^(d+1)-2)*(2^(d+1)-4)*(2^(d+1)-8) := by
  rw [←frames_card hd]
  have eq := card_eq_sum_card_fiberwise (s:=frames d) (t:=forbiddenFamily g)
    (f:=fun m => jointCut g (coordinatePair m)) (fun m hm => mem_image_of_mem _ hm)
  rw [eq]
  have fibre (K) (hk : K∈forbiddenFamily g) := six_presentations (frames d) coordinatePair pair_injective
    (fun _ hm => frame_surjective (mem_filter.mp hm).2) frames_closed g hk
  simpa [mul_comm] using (sum_congr (s₁:=forbiddenFamily g) rfl fun K hk => (fibre K hk).symm)

#print axioms independent_of_rows
#print axioms forbidden_exact
end
end Erdos722.IndexFourMotions
