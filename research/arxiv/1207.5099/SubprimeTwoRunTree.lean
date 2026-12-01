import SubprimeTwoRunBoxes

/-! Single cells and bisections in the finite parameter grid. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».TwoRun

def oneCell (B : Box) : Bool := axes.all (fun i => (B i).first == (B i).last)

def firstIndex (B : Box) (i : Axis) : ℕ := (B i).first

def lowerHalf (B : Box) (i : Axis) (k : ℕ) : Box := Function.update B i ⟨(B i).first,k⟩
def upperHalf (B : Box) (i : Axis) (k : ℕ) : Box := Function.update B i ⟨k+1,(B i).last⟩

end Arxiv.«1207.5099».TwoRun
