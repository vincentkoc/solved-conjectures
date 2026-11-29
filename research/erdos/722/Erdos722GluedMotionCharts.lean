import Erdos722SingleMotionColumns

/-! # A common choice of fibre coordinates for a maximal group -/
namespace Erdos722.MaximalMotions
open Finset FourPoint
open scoped Classical
noncomputable section
namespace Frame
variable {d : ℕ} (F : Frame d)

theorem column_overlap (hd : 2≤d) (i j : Option (Fin d)) {x y : Cube d}
    (ix : bit i x=1) (jx : bit j x=1) (iy : bit i y=1) (jy : bit j y=1)
    {a b : Fibre} (eq : F.column i x a=F.column j x b) : F.column i y a=F.column j y b := by
  obtain ⟨k,ik,jk⟩ := third_index hd i j
  exact propagate_overlap ik jk (F.agreement (Pi.single i a) (Pi.single j b))
    (fun z iz jz => (F.column_zero hd i iz a).trans (F.column_zero hd j jz b).symm) ix jx iy jy eq

/-- Change from the origin chart's input coordinate to the chart at the given basis mark. -/
def align (hd : 2≤d) (i : Option (Fin d)) : Fibre ≃+ Fibre :=
  let h := common_pair hd none i
  (F.chart hd none h.choose h.choose_spec.1).trans (F.chart hd i h.choose h.choose_spec.2).symm

theorem align_at (hd : 2≤d) (i : Option (Fin d)) {x : Cube d}
    (o : bit none x=1) (h : bit i x=1) (v : Fibre) :
    F.column none x v=F.column i x (F.align hd i v) := by
  let p := common_pair hd none i
  apply F.column_overlap hd none i p.choose_spec.1 p.choose_spec.2 o h
  exact ((F.chart hd i p.choose p.choose_spec.2).apply_symm_apply _).symm

theorem aligned_agreement (hd : 2≤d) (i j : Option (Fin d)) {x : Cube d}
    (hi : bit i x=1) (hj : bit j x=1) (v : Fibre) :
    F.column i x (F.align hd i v)=F.column j x (F.align hd j v) := by
  obtain ⟨y,oy,iy,jy⟩ := common_triple hd none i j
  exact F.column_overlap hd i j iy jy hi hj
    ((F.align_at hd i oy iy v).symm.trans (F.align_at hd j oy jy v))

def gauge (hd : 2≤d) (x : Cube d) : Fibre ≃+ Fibre :=
  let h := some_active x
  (F.align hd h.choose).trans (F.chart hd h.choose x h.choose_spec)

theorem gauge_at (hd : 2≤d) (i : Option (Fin d)) {x : Cube d} (hi : bit i x=1) (v : Fibre) :
    F.gauge hd x v=F.column i x (F.align hd i v) :=
  F.aligned_agreement hd _ i (some_active x).choose_spec hi v

theorem gauge_origin (hd : 2≤d) (v : Fibre) : F.gauge hd 0 v=v := by
  have ho : bit (none : Option (Fin d)) (mark none)=1 := by simp [bit_mark]
  have h := (F.gauge_at hd none ho v).trans (F.align_at hd none ho ho v).symm
  exact h.trans (by simp [column_mark])

#print axioms column_overlap
#print axioms align_at
#print axioms aligned_agreement
#print axioms gauge_at
#print axioms gauge_origin
end Frame
end
end Erdos722.MaximalMotions
