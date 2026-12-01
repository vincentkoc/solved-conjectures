import CunninghamJonesDyadicOrbitWeight
import CunninghamCoefficientSlices

/-! A bounded search of the reflected coefficients with the proven orbit
multiplicity charged for each marked entry. -/
namespace CunninghamChain.CyclicJones.Weighted
open CoefficientSlices

abbrev State := List ℤ × List ℤ × ℕ

def cost (c : ℤ) (i : ℕ) (x y : ℤ) :=
  copies c i*(x-1).natAbs^2+copies c (-1-(i:ℤ))*(y-1).natAbs^2

def children (c : ℤ) (s : State) : List State :=
  let (a,b,E) := s
  let i := a.length
  let T : ℤ := 342+i-dot a b.reverse.tail
  let r : ℤ := (E/(copies c i)).sqrt
  let residue := T%18
  let lo := (1-r-residue)/18
  let hi := (1+r-residue)/18
  (List.range (hi-lo+1).toNat).filterMap fun (n : ℕ) =>
    let x := residue+18*(lo+(n:ℤ))
    let y := (T-19*x)/18
    let charge := cost c i x y
    if 19*x+18*y=T ∧ charge≤E then some (x::a,y::b,E-charge) else none

def closed (c : ℤ) : ℕ → State → Bool
  | 0,_ => false
  | n+1,s => (children c s).all (closed c n)

def initial (c : ℤ) : State := ([18],[19],116281-cost c 0 18 19)

theorem child_of_budget {c : ℤ} (a b : List ℤ) (E : ℕ) (x y : ℤ)
    (bound : cost c a.length x y≤E)
    (rel : 19*x+18*y=342+(a.length:ℤ)-dot a b.reverse.tail) :
    (x::a,y::b,E-cost c a.length x y) ∈ children c (a,b,E) := by
  let i := a.length
  let T : ℤ := 342+i-dot a b.reverse.tail
  let r : ℤ := (E/(copies c i)).sqrt
  let residue := T%18
  let lo := (1-r-residue)/18
  let hi := (1+r-residue)/18
  change cost c i x y≤E at bound
  change 19*x+18*y=T at rel
  have partialCost : (x-1).natAbs^2*copies c i≤E := by
    rw [Nat.mul_comm]
    exact (Nat.le_add_right ..).trans bound
  have sq := (Nat.le_div_iff_mul_le (copies_pos c i)).mpr partialCost
  have abs := Nat.le_sqrt'.mpr sq
  have limits : 1-r≤x ∧ x≤1+r := by dsimp [r];omega
  have exactX : residue+18*((x-residue)/18)=x := by dsimp [residue];omega
  have lower : lo≤(x-residue)/18 := by dsimp [lo];omega
  have upper : (x-residue)/18≤hi := by dsimp [hi];omega
  let j := ((x-residue)/18-lo).toNat
  have jlt : j<(hi-lo+1).toNat := by dsimp [j];omega
  have xeq : residue+18*(lo+(j:ℤ))=x := by dsimp [j];omega
  have yeq : (T-19*x)/18=y := by omega
  apply List.mem_filterMap.mpr
  refine ⟨j,List.mem_range.mpr jlt,?_⟩
  change (let u := residue+18*(lo+(j:ℤ));let v := (T-19*u)/18
          if 19*u+18*v=T ∧ cost c i u v≤E then some (u::a,v::b,E-cost c i u v) else none)=_
  simp only [xeq,yeq,rel,bound,and_self,if_true]
  rfl

/-- The check has no accepting terminal. It certifies that every possible
state runs out of children before the prescribed number of steps. -/
theorem open_path {c : ℤ} (S : ℕ → State) {d : ℕ}
    (follow : ∀ i<d,S (i+1)∈children c (S i)) :
    closed c d (S 0)=false := by
  induction d generalizing S with
  | zero => rfl
  | succ d ih =>
    apply Bool.eq_false_iff.mpr
    intro ok
    have next := List.all_eq_true.mp ok _ (follow 0 (by omega))
    have tail := ih (fun i => S (i+1)) (fun i h => follow (i+1) (by omega))
    exact Bool.noConfusion (tail.symm.trans next)

#print axioms child_of_budget
#print axioms open_path
end CunninghamChain.CyclicJones.Weighted
