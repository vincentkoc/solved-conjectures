import Green51FrameTables

/-! # Encoded affine permutations of the frame labels -/

open Finset Green50Downsets Green51FrameMaps Green51FrameTables Green51FrameGrowth
open Green51SystematicChecks Green51TenDimensions Green51TwentyOrbitClassification
open Green51ExtensionBits Green51FrameObstructions
open scoped Classical Pointwise
namespace Green51FrameRows
local notation "V" => Cube 12

def baseLabels : List ℕ := [0,1,2,4,8,16,32,64,128,256,512,1024,2048]

theorem frame_sites : sites baseLabels=frame := by decide +kernel

def labels (extra : List ℕ) := baseLabels ++ extra

theorem spanning (extra : List ℕ) : frame ⊆ sites (labels extra) := by
  rw [←frame_sites]
  intro x h
  simpa [sites,labels] using Or.inl (b:=x∈extra.map (point 12)) (List.mem_toFinset.mp h)

private def digit (code i : ℕ) := (code >>> (5*i)) % 32

/-- The thirteen five-bit digits name the images of the origin and unit sites. -/
def matrix (b : List ℕ) (code : ℕ) : ℕ × Columns :=
  let t := b.getD (digit code 0) 0
  (t,(List.finRange 12).map (fun i => (i,b.getD (digit code (i.val+1)) 0 ^^^ t)))

def imageOK (a b : List ℕ) (m : ℕ × Columns) : Bool :=
  decide ((a.map (applyWord m.1 m.2)).toFinset=b.toFinset)

structure Extension where
  x : ℕ
  dest : ℕ
  code : ℕ

def rootOK (a : List ℕ) (next : List (List ℕ)) (r : Extension) : Bool :=
  let b := labels (next.getD r.dest [])
  decide (r.dest<next.length) && imageOK (r.x::a) b (matrix b r.code)

def nextSets (next : List (List ℕ)) := next.map (fun l => sites (labels l))

theorem row {extra : List ℕ} {next : List (List ℕ)}
    (gens : List ℕ) (rs : List Extension) (tape : List (ℕ × ℕ))
    (nd : (labels extra).Nodup) (bounded : (labels extra).all (· < 4096) = true)
    (auto : gens.all (fun c => imageOK (labels extra) (labels extra) (matrix (labels extra) c))=true)
    (reps : rs.all (rootOK (labels extra) next)=true)
    (sum : bits (forbidden (labels extra)) |||
      run (gens.map (matrix (labels extra))) tape (bits (rs.map Extension.x)) = 2^4096-1) :
    ∀ y∉sites (labels extra), (¬∃ p,FlatAt (insert y (sites (labels extra))) p) →
      ∃ C∈nextSets next,SameOrbit (insert y (sites (labels extra))) C := by
  apply complete (spanning extra) _ _ _ sum
  · apply nd.map_on
    intro x hx y hy eq
    exact Green51TwentyCodeModels.decode_injective (of_decide_eq_true (List.all_eq_true.mp bounded x hx))
      (of_decide_eq_true (List.all_eq_true.mp bounded y hy)) eq
  · intro m hm
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hm
    exact of_decide_eq_true (List.all_eq_true.mp auto c hc)
  · intro x hx
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
    have cond := Bool.and_eq_true_iff.mp (List.all_eq_true.mp reps r hr)
    have low : r.dest<next.length := of_decide_eq_true cond.1
    apply representative (of_decide_eq_true cond.2) (spanning _)
    exact List.mem_map.mpr ⟨_,by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem low],rfl⟩

end Green51FrameRows
#print axioms Green51FrameRows.row
