import Green51ThinnedAddressInputs

/-! # Rounded retained size and a finite obstruction at the half leading coefficient -/

open scoped Pointwise

open Finset Green50Downsets Green51PopularLayers Green53ParityThreshold Module
open scoped Classical
namespace Green51ThinnedAddresses

def retain (s : ℕ) := 2^(dimension s)/(4*dimension s)

theorem floor_bounds (s : ℕ) :
    4*dimension s*retain s≤2^(dimension s) ∧
    2^(dimension s)<4*dimension s*(retain s+1) := by
  have n : 0<dimension s := by unfold dimension; positivity
  have pos : 0<4*dimension s := by omega
  have eq := Nat.mod_add_div (2^(dimension s)) (4*dimension s)
  have rem := Nat.mod_lt (2^(dimension s)) pos
  unfold retain
  rw [Nat.mul_add,Nat.mul_one]
  omega

theorem retain_cap (s : ℕ) : 4*retain s≤2^(2^s+1) := by
  have h := (floor_bounds s).1
  have grow : 2^s≤dimension s := by unfold dimension;omega
  have t := Nat.mul_le_mul_right (4*retain s) grow
  have bound : 2^s*(4*retain s)≤2^s*2^(2^s+1) := by
    calc _ ≤ dimension s*(4*retain s) := t
         _ = 4*dimension s*retain s := by ring
         _ ≤ _ := by simpa only [dimension,pow_add (a:=2) (2^s+1) s,mul_comm (2^(2^s+1))] using h
  exact Nat.le_of_mul_le_mul_left bound (by positivity)

theorem square_budget {n : ℕ} (hn : 4≤n) : n*n≤2^n := by
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ]; nlinarith [Nat.mul_le_mul_left n (show 3≤n by omega)]

theorem endpoint_example (s : ℕ) (hs : 2 ≤ s) :
    ∃ A : Finset (Cube (dimension s)),
      2*dimension s*2^(dimension s)≤4*dimension s*A.card+(s+5)*2^(dimension s) ∧
      ∀ H : Submodule F (Cube (dimension s)), dimension s≤finrank F H+1 →
        ∃ z∈H, 2*dimension s*(representatives A z).card≤2^(dimension s) := by
  let n := dimension s
  let m := 2^s
  let k := retain s
  let p := 2^n
  let A := input s k
  have vol : 4*A.card=p+4*m*k := volume s k (retain_cap s)
  obtain ⟨low,hi⟩ := floor_bounds s
  change 4*n*k≤p at low
  change p<4*n*(k+1) at hi
  have size : n=m+1+s := rfl
  have mm : m≤n := by omega
  have hm : 0 < m := by dsimp [m]; positivity
  have hn : 4≤n := by omega
  have mx : m*n≤p := (Nat.mul_le_mul_right n mm).trans (square_budget hn)
  refine ⟨A,?_,?_⟩
  · change 2*n*p≤4*n*A.card+(s+5)*p
    have cost := Nat.mul_le_mul_left m hi.le
    have cnt := congrArg (fun x : ℕ => n*x) vol
    have id := congrArg (fun x : ℕ => x*p) size
    nlinarith only [cost,cnt,id,mx]
  · intro H hh
    obtain ⟨z,hz,cap⟩ := witness s k H hh
    refine ⟨z,hz,?_⟩
    change 2*n*(representatives A z).card≤p
    have v := Nat.mul_le_mul_left (2*n) cap
    change _≤2*n*(2*k) at v
    nlinarith only [v,low]

end Green51ThinnedAddresses

#print axioms Green51ThinnedAddresses.retain
#print axioms Green51ThinnedAddresses.floor_bounds
#print axioms Green51ThinnedAddresses.retain_cap
#print axioms Green51ThinnedAddresses.square_budget
#print axioms Green51ThinnedAddresses.endpoint_example
