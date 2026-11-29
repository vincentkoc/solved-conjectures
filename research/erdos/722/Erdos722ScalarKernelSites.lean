import Erdos722BinaryPointPairBlock
import Erdos722BinaryScalarProbes

/-! # Recover the four sites of an affine base block from its three scalar evaluations -/
namespace Erdos722.IndexFourMotions
open Finset QuadCompletion QuadSwitch FourPoint LatinFillings PathTransport MaximalMotions EditSpectrum IndexTwoMotions
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

def scalarAt (x : Cube d) : Scalars d →+ ZMod 2 where
  toFun z := ∑ i,bit i x*z i
  map_zero' := by simp
  map_add' a b := by simp [mul_add,sum_add_distrib]

theorem point_test (x : Cube d) (i : Fin d) : scalarAt x (Pi.single (some i) 1)=x i := by
  change (∑ k,bit k x*Pi.single (M:=fun _ => ZMod 2) (some i) 1 k)=x i
  rw [sum_eq_single (some i)]
  · simp [bit]
  · intro k _ ne;simp [Pi.single,Function.update_of_ne ne]
  · simp

theorem scalar_ones (x : Cube d) : scalarAt x 1=1 := by
  simp [scalarAt,bit,add_assoc,CharTwo.add_self_eq_zero]

theorem fst_evaluate (x : Cube d) (v : Datum d) : (evalAt x v).1=scalarAt x (fun i => (v i).1) := by
  change (AddMonoidHom.fst (ZMod 2) (ZMod 2)) (∑ i,bit i x • v i)=∑ i,bit i x*(v i).1
  rw [map_sum]
  rfl

theorem read_fst (B : Block d) (v : Datum d) (j : Fin 3) :
    (restriction B v j).1=scalarRead B (fun i => (v i).1) j :=
  fst_evaluate _ _

theorem scalar_onto (B : Block d) : Function.Surjective (scalarRead B) := by
  intro y
  obtain ⟨v,h⟩ := restriction_onto B (fun j => (y j,0))
  exact ⟨_,funext fun j => (read_fst B v j).symm.trans (congrArg Prod.fst (congrFun h j))⟩

def slot (i : Fin 4) (v : Fin 3 → ZMod 2) : ZMod 2 := Fin.lastCases (v 0+v 1+v 2) (fun j => v j) i

theorem slot_read (hd : 3≤d) (B : Block d) (z : Scalars d) (j : Fin 4) :
    slot j (scalarRead B z)=scalarAt (siteOrder d B j).val z := by
  let g : Gauge d := fun _ => AddEquiv.refl _
  let v : Datum d := fun i => (z i,0)
  have coord := congrArg Prod.fst (block_coordinates hd g 0 B v j)
  have h := fst_evaluate (siteOrder d B j).val v
  change (evalAt (siteOrder d B j).val v).1=scalarAt (siteOrder d B j).val z at h
  rw [←h,←coord]
  refine Fin.lastCases ?_ (fun k => ?_) j
  · change scalarRead B z 0+scalarRead B z 1+scalarRead B z 2=
      (restriction B v 0).1+(restriction B v 1).1+(restriction B v 2).1
    rw [read_fst,read_fst,read_fst]
  · simpa only [slot,coordinate,Fin.lastCases_castSucc,AddMonoidHom.coe_mk,ZeroHom.coe_mk] using (read_fst B v k).symm

theorem slot_class (f : (Fin 3 → ZMod 2) →+ ZMod 2) (h : f 1=1) : ∃ j,∀ t, f t=slot j t := by
  let e (i : Fin 3) : Fin 3 → ZMod 2 := Pi.single i 1
  have expand (t : Fin 3 → ZMod 2) : t=∑ i,t i • e i := by
    funext j
    rw [Finset.sum_apply,sum_eq_single j]
    · simp [e]
    · intro k _ ne;simp [e,Pi.single,Function.update_of_ne ne.symm]
    · simp
  have linear (t : Fin 3 → ZMod 2) : f t=∑ i,t i*f (e i) := by
    conv_lhs => rw [expand t,map_sum]
    exact sum_congr rfl fun i _ => ZMod.map_smul f (t i) (e i)
  have parity : (∑ i,f (e i))=1 := by simpa only [Pi.one_apply,one_mul] using (linear 1).symm.trans h
  have cases : ∀ a : Fin 3 → ZMod 2,(∑ i,a i)=1 → ∃ j : Fin 4,∀ t : Fin 3 → ZMod 2,
      (∑ i,t i*a i)=slot j t := by decide +kernel
  obtain ⟨j,ev⟩ := cases _ parity
  exact ⟨j,fun t => (linear t).trans (ev t)⟩

theorem kernel_reads_site (hd : 3≤d) (B : Block d) (x : Cube d) :
    (∀ z,scalarRead B z=0 → scalarAt x z=0) ↔ x∈B.val := by
  constructor
  · intro test
    let E := scalarAt x
    let R := scalarRead B
    have ker : R.ker≤E.ker := fun z hz => test z hz
    let f := R.liftOfSurjective (scalar_onto B) ⟨E,ker⟩
    have eq (z) : f (R z)=E z := R.liftOfRightInverse_comp_apply _ _ _ _
    have one : R 1=1 := funext fun j => scalar_ones _
    obtain ⟨j,eval⟩ := slot_class f (one ▸ (eq 1).trans (scalar_ones x))
    have matchPoint : x=(siteOrder d B j).val := by
      funext i
      let z : Scalars d := Pi.single (some i) 1
      exact (point_test x i).symm.trans (((eq z).symm.trans ((eval _).trans (slot_read hd B z j))).trans (point_test _ i))
    exact matchPoint ▸ (siteOrder d B j).prop
  · intro inside z hz
    obtain ⟨j,eq⟩ := (siteOrder d B).surjective ⟨x,inside⟩
    have h := slot_read hd B z j
    rw [eq,hz] at h
    exact h.symm.trans ((by decide +kernel : ∀ j : Fin 4,slot j 0=0) j)

#print axioms scalar_onto
#print axioms slot_class
#print axioms kernel_reads_site
end
end Erdos722.IndexFourMotions
