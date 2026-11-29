import Erdos722DirectedCycleKernels
import Erdos722SixtyLocalBlockCuts
import Erdos722EqualPlanePresentations

/-! # Recovering the ordered pair of sites from an index-four cycle relation -/
namespace Erdos722.PlaneSpectrum
open Finset FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions EditSpectrum
  IndexTwoMotions IndexFourMotions
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

def pointCycle (x y : Cube d) := evalAt x+cycle.comp (evalAt y)

theorem cycle_at_block (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) (B : Block d) (i j : Fin 4) :
    (cyclePair i j).comp (restriction B)=pointCycle (siteOrder d B i).val (siteOrder d B j).val := by
  apply AddMonoidHom.ext
  intro v
  change coordinate i (restriction B v)+cycle (coordinate j (restriction B v))=_
  rw [block_coordinates hd g u,block_coordinates hd g u]
  rfl

theorem eval_triple {x y z : Cube d} (xy : x≠y) (xz : x≠z) (yz : y≠z) (a b c : Fibre) :
    ∃ v : Datum d,evalAt x v=a ∧ evalAt y v=b ∧ evalAt z v=c := by
  obtain ⟨f,hf,hx,hy,hz⟩ := affine_three_sites xy xz yz a b c
  let v := fun i => f (mark i)
  have ev (t : Cube d) : evalAt t v=f t := congrFun (interpolate_unique f hf) t
  exact ⟨v,(ev x).trans hx,(ev y).trans hy,(ev z).trans hz⟩

theorem eval_pair (hd : 3≤d) {x y : Cube d} (xy : x≠y) (a b : Fibre) :
    ∃ v : Datum d,evalAt x v=a ∧ evalAt y v=b := by
  obtain ⟨_,hx,hy,z,hz⟩ := block_pair_outside hd x y
  obtain ⟨v,h,k,_⟩ := eval_triple (z:=z) xy (fun h => hz (h ▸ hx)) (fun h => hz (h ▸ hy)) a b 0
  exact ⟨v,h,k⟩

theorem cycle_probe (x y : Cube d) (z : Scalars d) :
    rowMap (pointCycle x y) z=0 ↔ scalarAt x z=0 ∧ scalarAt y z=0 := by
  have atSite (a : Cube d) (w : Fibre) : evalAt a (liftScalar w z)=scalarAt a z • w := by
    change (∑ i,bit i a • (z i • w))=(∑ i,bit i a*z i) • w
    simp only [sum_smul,smul_smul]
  have finite : ∀ a b : ZMod 2,
      (a • ((1,0):Fibre)+cycle (b • (1,0)),a • ((0,1):Fibre)+cycle (b • (0,1)))=(0 : Fibre×Fibre) ↔ a=0 ∧ b=0 := by decide +kernel
  change (pointCycle x y (liftScalar (1,0) z),pointCycle x y (liftScalar (0,1) z))=(0 : Fibre×Fibre) ↔ _
  simpa only [pointCycle,AddMonoidHom.add_apply,AddMonoidHom.comp_apply,atSite] using finite (scalarAt x z) (scalarAt y z)

theorem cycle_reads {x y : Cube d} (xy : x≠y) (t : Cube d) :
    (∀ z,rowMap (pointCycle x y) z=0 → scalarAt t z=0) ↔ t=x ∨ t=y := by
  constructor
  · intro read
    by_contra! off
    obtain ⟨v,h,k,r⟩ := eval_triple xy off.1.symm off.2.symm 0 0 (1,0)
    let z : Scalars d := fun i => (v i).1
    have ev (a : Cube d) : scalarAt a z=(evalAt a v).1 := (fst_evaluate a v).symm
    have f := read z ((cycle_probe ..).mpr ⟨(ev x).trans (congrArg Prod.fst h),(ev y).trans (congrArg Prod.fst k)⟩)
    rw [ev,r] at f
    exact one_ne_zero f
  · rintro (rfl|rfl) z h
    · exact ((cycle_probe ..).mp h).1
    · exact ((cycle_probe ..).mp h).2

theorem same_probe {P Q : Datum d →+ Fibre} (h : P.ker=Q.ker) (z : Scalars d) : rowMap P z=0 ↔ rowMap Q z=0 := by
  have eq (v : Datum d) : P v=0 ↔ Q v=0 := SetLike.ext_iff.mp h v
  change (_,_)=(0,0) ↔ (_,_)=(0,0)
  simp only [Prod.mk.injEq]
  exact (eq _).and (eq _)

theorem point_cycle_unique (hd : 3≤d) (g : Gauge d) {x y u v : Cube d} (xy : x≠y) (uv : u≠v)
    (eq : jointCut g (pointCycle x y)=jointCut g (pointCycle u v)) : x=u ∧ y=v := by
  have h := (joint_iff_ker ..).mp eq
  have sites (t : Cube d) : t=x ∨ t=y ↔ t=u ∨ t=v := by
    rw [←cycle_reads xy,←cycle_reads uv]
    exact forall_congr' fun z => by rw [same_probe h]
  rcases (sites x).mp (Or.inl rfl) with rfl|rfl
  · exact ⟨rfl,((sites y).mp (Or.inr rfl)).resolve_left xy.symm⟩
  · have e := ((sites y).mp (Or.inr rfl)).resolve_right xy.symm
    subst u
    obtain ⟨t,ex,ey⟩ := eval_pair hd xy (cycle (1,0)) (1,0)
    have atX : pointCycle x y t=0 := by
      change evalAt x t+cycle (evalAt y t)=0
      rw [ex,ey];decide
    have atY : pointCycle y x t=0 := (SetLike.ext_iff.mp h t).mp atX
    change evalAt y t+cycle (evalAt x t)=0 at atY
    rw [ex,ey] at atY
    exact False.elim ((by decide : ((1,0):Fibre)+cycle (cycle (1,0))≠0) atY)

#print axioms cycle_reads
#print axioms point_cycle_unique
end
end Erdos722.PlaneSpectrum