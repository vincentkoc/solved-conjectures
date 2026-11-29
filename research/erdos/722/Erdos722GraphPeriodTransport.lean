import Erdos722BinaryPeriodCharacters
import Erdos722InterpolatedAnchorMotions

/-! # Common periods in the coordinates of a maximal filling -/
namespace Erdos722.IndexTwoMotions
open Equiv Finset QuadCompletion QuadSwitch FourPoint LatinFillings PathTransport MaximalMotions EditSpectrum
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

def inputs : Assignment →+ Word where
  toFun t i := t i.castSucc
  map_zero' := rfl
  map_add' _ _ := rfl

def graphRow (x : Word) (y : Fibre) : Assignment := Fin.lastCases y x

theorem accepts_value (q : Quasigroup) (t : Assignment) : accepts q t ↔ value q (inputs t)=t 3 :=
  (Equiv.symm_apply_eq symbols).symm

theorem fixed_period {t : Assignment} (zero : ∑ j,t j=0) (q : Quasigroup) :
    fixedBy t q ↔ Period q (inputs t) := by
  have last : t 3=total (inputs t) := by
    rw [Fin.sum_univ_four] at zero
    change t 3=t 0+t 1+t 2
    exact (show ∀ a b : Fibre,a+b=0 → b=a by decide +kernel) _ _ zero
  have cancel (a b : Fibre) : a+b+b=a := by rw [add_assoc,fibre_double,add_zero]
  have eqv (x : Word) : defect q (x+inputs t)=defect q x ↔ value q (x+inputs t)=value q x+t 3 := by
    unfold defect
    rw [show total (x+inputs t)=total x+total (inputs t) from totalHom.map_add ..]
    rw [←last,←add_assoc,add_right_comm,add_right_cancel_iff]
    exact ⟨fun h => (cancel _ _).symm.trans (congrArg (·+t 3) h),fun h => h ▸ cancel _ _⟩
  constructor
  · intro h x
    apply (eqv x).mpr
    let r := graphRow x (value q x)
    have inp : inputs r=x := by funext j; simp [inputs,r,graphRow]
    have out : r 3=value q x := Fin.lastCases_last ..
    have acc := h r ((accepts_value q r).mpr (by rw [inp,out]))
    simpa only [accepts_value,map_add,inp,Pi.add_apply,out] using acc
  · intro h r acc
    rw [accepts_value,map_add,Pi.add_apply,(eqv _).mp (h _),(accepts_value q r).mp acc]

def gaugePull (g : Gauge d) (B : Block d) (q : Quasigroup) : Quasigroup :=
  (FourSymbolTranslations.relabelEquiv (fun j => symbols.permCongr (g (siteOrder d B j).val).toEquiv)).symm q

theorem gauge_push_pull (g : Gauge d) (B : Block d) (q : Quasigroup) :
    inGauge g B (gaugePull g B q)=q :=
  (FourSymbolTranslations.relabelEquiv (fun j => symbols.permCongr (g (siteOrder d B j).val).toEquiv)).apply_symm_apply q

/-- Pull a table back across independent additive charts on all four coordinates. -/
theorem fixed_gauge_pull (g : Gauge d) (B : Block d) (q : Quasigroup) (t : Cube d → Fibre) :
    fixedBy (localShift t B) q ↔ fixedBy (readBlock g B t) (gaugePull g B q) := by
  let e (j : Symbol) := g (siteOrder d B j).val
  let push : Assignment ≃+ Assignment := AddEquiv.piCongrRight e
  have acceptance (x : Assignment) : accepts q (push x) ↔ accepts (gaugePull g B q) x := by
    conv_lhs => rw [←gauge_push_pull g B q]
    simpa only [inGauge,push,e,accepts,Equiv.permCongr_apply,Equiv.symm_apply_apply,
      AddEquiv.toEquiv_eq_coe,AddEquiv.coe_toEquiv,AddEquiv.piCongrRight_apply] using
      graph_relabel (gaugePull g B q) (fun j => symbols.permCongr (e j).toEquiv) (fun j => symbols (x j))
  have shift : push (readBlock g B t)=localShift t B := funext fun j => (e j).apply_symm_apply _
  constructor
  · intro h x hx
    apply (acceptance _).mp
    rw [map_add,shift]
    exact h _ ((acceptance _).mpr hx)
  · intro h y hy
    obtain ⟨x,rfl⟩ := push.surjective y
    have fixed := (acceptance _).mpr (h x ((acceptance x).mp hy))
    rwa [map_add,shift] at fixed

#print axioms fixed_period
#print axioms fixed_gauge_pull
end
end Erdos722.IndexTwoMotions
