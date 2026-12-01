import CunninghamJonesSmoothSuccessorBudget
import CunninghamCoefficientSlices

/-! The reflected coefficient relation with both the pointwise fibre
bounds and one accumulated quotient budget. -/

namespace CunninghamChain.CyclicJones.SmoothFold
open CoefficientSlices

abbrev State := List ℤ × List ℤ × ℕ

def within (D : ℕ) (C z x : ℤ) : Prop := orbitSize D C z*(x-1).natAbs≤341
instance (D : ℕ) (C z x : ℤ) : Decidable (within D C z x) := by unfold within;infer_instance

def children (D s : ℕ) (C : ℤ) (state : State) : List State :=
  let (a,b,E) := state
  let i := a.length
  let T : ℤ := 342+i-dot a b.reverse.tail
  let r : ℤ := (341 / orbitSize D C i : ℕ)
  let residue := T%18
  let lo := (1-r-residue)/18
  let hi := (1+r-residue)/18
  (List.range (hi-lo+1).toNat).filterMap fun (n : ℕ) =>
    let x := residue+18*(lo+(n:ℤ))
    let y := (T-19*x)/18
    let charge := cost D s C i x y
    if 19*x+18*y=T ∧ within D C i x ∧ within D C (-1-(i:ℤ)) y ∧ charge≤E then
      some (x::a,y::b,E-charge)
    else none

def closed (D s : ℕ) (C : ℤ) : ℕ → State → Bool
  | 0,_ => false
  | n+1,state => (children D s C state).all (closed D s C n)

def kills (D s : ℕ) (C : ℤ) (n : ℕ) : Bool :=
  if within D C 0 18 ∧ within D C (-1) 19 ∧ cost D s C 0 18 19≤116281 then
    closed D s C (n-1) ([18],[19],116281-cost D s C 0 18 19)
  else true

theorem child_mem {D s : ℕ} {C : ℤ} (pos : 0<D) (a b : List ℤ) (E : ℕ) (x y : ℤ)
    (left : within D C a.length x) (right : within D C (-1-(a.length:ℤ)) y)
    (bound : cost D s C a.length x y≤E)
    (rel : 19*x+18*y=342+(a.length:ℤ)-dot a b.reverse.tail) :
    (x::a,y::b,E-cost D s C a.length x y) ∈ children D s C (a,b,E) := by
  let i := a.length
  let T : ℤ := 342+i-dot a b.reverse.tail
  let r : ℤ := (341/orbitSize D C i:ℕ)
  let residue := T%18
  let lo := (1-r-residue)/18
  let hi := (1+r-residue)/18
  change 19*x+18*y=T at rel
  have op : 0<orbitSize D C i := Nat.div_pos (Nat.le_of_dvd pos (Nat.gcd_dvd_left ..)) (Nat.gcd_pos_of_pos_left _ pos)
  have abs : (x-1).natAbs≤341/orbitSize D C i := (Nat.le_div_iff_mul_le op).mpr (by
    simpa [within,Nat.mul_comm] using left)
  have aa : ((x-1).natAbs:ℤ)≤r := Int.ofNat_le.mpr abs
  have limits : 1-r≤x ∧ x≤1+r := by omega
  have exactX : residue+18*((x-residue)/18)=x := by dsimp [residue];omega
  have lower : lo≤(x-residue)/18 := by dsimp [lo];omega
  have upper : (x-residue)/18≤hi := by dsimp [hi];omega
  let h := ((x-residue)/18-lo).toNat
  have hl : h<(hi-lo+1).toNat := by dsimp [h];omega
  have xe : residue+18*(lo+(h:ℤ))=x := by dsimp [h];omega
  have ye : (T-19*x)/18=y := by omega
  apply List.mem_filterMap.mpr
  refine ⟨h,List.mem_range.mpr hl,?_⟩
  change (let u := residue+18*(lo+(h:ℤ));let v := (T-19*u)/18
    if 19*u+18*v=T ∧ within D C i u ∧ within D C (-1-(i:ℤ)) v ∧ cost D s C i u v≤E then
      some (u::a,v::b,E-cost D s C i u v) else none)=_
  change within D C i x at left
  change within D C (-1-(i:ℤ)) y at right
  change cost D s C i x y≤E at bound
  simp only [xe,ye,rel,left,right,bound,and_self,if_true]
  rfl

theorem open_path {D s : ℕ} {C : ℤ} (S : ℕ→State) {d : ℕ}
    (follow : ∀ i<d,S (i+1)∈children D s C (S i)) : closed D s C d (S 0)=false := by
  induction d generalizing S with
  | zero => rfl
  | succ d ih =>
    apply Bool.eq_false_iff.mpr
    intro ok
    have next := List.all_eq_true.mp ok _ (follow 0 (by omega))
    have tail := ih (fun i => S (i+1)) (fun i h => follow (i+1) (by omega))
    exact Bool.noConfusion (tail.symm.trans next)

#print axioms child_mem
#print axioms open_path
end CunninghamChain.CyclicJones.SmoothFold
