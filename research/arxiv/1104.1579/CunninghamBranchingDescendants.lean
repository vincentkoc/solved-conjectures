import CunninghamBranchingNodes

/-! Concatenation and the binary encoding of every mixed-sign path. -/
namespace CunninghamChain.Branching

def append (u v : Node) : Node := (u.1+v.1,2^v.1*u.2+v.2)

theorem append_valid {u v : Node} (hu : Valid u) (hv : Valid v) : Valid (append u v) := by
  change 2^v.1*u.2+v.2<2^(u.1+v.1)
  change v.2<2^v.1 at hv
  change u.2<2^u.1 at hu
  calc
    _ < 2^v.1*(u.2+1) := by rw [Nat.mul_add,Nat.mul_one];omega
    _ ≤ 2^v.1*2^u.1 := Nat.mul_le_mul_left _ hu
    _ = _ := by rw [pow_add,Nat.mul_comm]

theorem value_append (u v : Node) (n : ℕ) : value (value n u - 1) v=value n (append u v) := by
  simp only [value,slope,shift,append,pow_add]
  rw [show 2^u.1*n+(2*u.2+1)-1=2^u.1*n+2*u.2 by omega]
  ring

theorem append_spine_iff (first : Bool) (j : ℕ) (v : Node) :
    append (spine first j) v=spine first (j+v.1) ↔ v=spine first v.1 := by
  rcases v with ⟨h,i⟩
  cases first
  · simp [append,spine]
  · have pj : 0<(2:ℕ)^j := by positivity
    have ph : 0<(2:ℕ)^h := by positivity
    have split : 2^h*(2^j-1)+(2^h-1)=2^(j+h)-1 := by
      rw [pow_add]
      have e : 2^j-1+1=2^j := by omega
      have f := congrArg (fun z : ℕ => 2^h*z) e
      simp only [Nat.mul_add,Nat.mul_one] at f
      rw [Nat.mul_comm (2^j)];omega
    simp [append,spine,←split]

theorem bits_bound (bs : List Bool) : bits bs<2^bs.length := by
  have aux (i : ℕ) : bs.foldl (fun z b => 2*z+(if b then 1 else 0)) i < 2^bs.length*(i+1) := by
    induction bs generalizing i with
    | nil => simp
    | cons b bs ih =>
      simp only [List.foldl_cons,List.length_cons,pow_succ]
      apply (ih _).trans_le
      rw [Nat.mul_assoc];apply Nat.mul_le_mul_left
      cases b <;> simp <;> try omega
  simpa [bits] using aux 0

theorem path_of_node (u : Node) (hu : Valid u) : ∃ bs : List Bool,bs.length=u.1 ∧ bits bs=u.2 := by
  rcases u with ⟨h,i⟩
  change i<2^h at hu
  induction h generalizing i with
  | zero => exact ⟨[],rfl,by simp only [bits,List.foldl_nil];symm;simpa using hu⟩
  | succ h ih =>
    obtain ⟨bs,len,enc⟩ := ih (i:=i/2) (by rw [pow_succ] at hu;omega)
    let b : Bool := decide (i%2=1)
    refine ⟨bs++[b],by simp [len],?_⟩
    change (bs++[b]).foldl _ 0=i
    rw [List.foldl_append]
    change 2*bits bs+(if b then 1 else 0)=i
    rw [enc]
    by_cases e : i%2=1 <;> simp [b,e] <;> omega

#print axioms value_append
#print axioms path_of_node
end CunninghamChain.Branching
