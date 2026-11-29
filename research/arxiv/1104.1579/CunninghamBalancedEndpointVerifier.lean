import CunninghamCoefficientSlices

/-! A finite coefficient search for a four-term polynomial with constant
coefficient one and high coefficients ℓ, −2ℓ, ℓ−1. -/
namespace CunninghamChain.EndpointSearch
open CoefficientSlices

def near (l : ℤ) := -2*l
def third (l : ℤ) := l-1
def lagOne (l : ℤ) := near l*(l+third l)
def lagTwo (l : ℤ) := l*third l
def interiorEnergy (l : ℤ) := (near l).natAbs^2+(third l).natAbs^2
def totalEnergy (l : ℤ) := 1+l.natAbs^2+interiorEnergy l

abbrev State := List ℤ × List ℤ × ℕ

def initial (l : ℤ) : State := ([1],[l],interiorEnergy l)

def matched (l : ℤ) (s : State) : Bool :=
  s.2.1.reverse.take 3 == [l,near l,third l]

def terminal (l : ℤ) (s : State) : Bool :=
  let (a,b,room) := s
  let mid := -(a.sum+b.sum)
  let possible (xs : List ℤ) := xs.length ≥ 6 &&
    dot xs (xs.drop 1) == lagOne l && dot xs (xs.drop 2) == lagTwo l
  (room == 0 && mid == 0 && possible (a.reverse++b)) ||
    (mid.natAbs^2 == room && possible (a.reverse++mid::b))

def edgeTarget (l : ℤ) (n : ℕ) : ℤ :=
  if n=1 then near l else if n=2 then third l else 0

def children (l : ℤ) (s : State) : List State :=
  let (a,b,room) := s
  let t := edgeTarget l a.length-dot a b.reverse.tail
  let radius := room.sqrt
  (List.range (2*radius+1)).filterMap fun (i : ℕ) =>
    let x := (i:ℤ)-radius
    let y := t-l*x
    let cost := x.natAbs^2+y.natAbs^2
    if cost≤room then some (x::a,y::b,room-cost) else none

/-- At each depth, either the high coefficients have already consumed all
energy, or a hypothetical alternative must extend both ends of the list. -/
def check (l : ℤ) : ℕ → State → Bool
  | 0,s => matched l s
  | j+1,s => matched l s || (!terminal l s && (children l s).all (check l j))

lemma child_mem (l : ℤ) (a b : List ℤ) (budget : ℕ) (x y : ℤ)
    (hw : x.natAbs^2+y.natAbs^2≤budget)
    (he : y+l*x=edgeTarget l a.length-dot a b.reverse.tail) :
    (x::a,y::b,budget-(x.natAbs^2+y.natAbs^2)) ∈ children l (a,b,budget) := by
  have hx : x.natAbs≤budget.sqrt := Nat.le_sqrt.mpr (by simpa [pow_two] using
    (show x.natAbs^2≤budget by omega))
  have code : (((x+budget.sqrt).toNat:ℕ):ℤ)-budget.sqrt=x := by omega
  unfold children
  apply List.mem_filterMap.mpr
  refine ⟨(x+budget.sqrt).toNat,List.mem_range.mpr (by omega : (x+budget.sqrt).toNat<2*budget.sqrt+1),?_⟩
  have hy : edgeTarget l a.length-dot a b.reverse.tail-l*x=y := by omega
  simp only [code,hy,hw,if_true]

#print axioms child_mem

end CunninghamChain.EndpointSearch
