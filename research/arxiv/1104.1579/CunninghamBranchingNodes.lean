import FormalConjectures.Arxiv.«1104.1579».CunninghamChain
import Mathlib

/-! Nodes reached by choosing the sign at each Cunningham step. -/
namespace CunninghamChain.Branching
open Finset

abbrev Node := ℕ × ℕ

def Valid (u : Node) := u.2<2^u.1
def slope (u : Node) : ℕ := 2^u.1
def shift (u : Node) : ℕ := 2*u.2+1
def value (n : ℕ) (u : Node) := slope u*n+shift u
def layer (h : ℕ) := (range (2^h)).image fun i => (h,i)
def tree (H : ℕ) := (range (H+1)).biUnion layer

theorem mem_tree {u : Node} {H : ℕ} : u∈tree H ↔ u.1≤H ∧ Valid u := by
  rcases u with ⟨j,i⟩
  simp [tree,layer,Valid]

theorem tree_size (H : ℕ) : (tree H).card≤2^(2*H) := by
  have sub : tree H ⊆ range (H+1) ×ˢ range (2^H) := by
    rintro ⟨j,i⟩ h
    obtain ⟨hj,hi⟩ := mem_tree.mp h
    exact mem_product.mpr ⟨mem_range.mpr (by omega),
      mem_range.mpr (hi.trans_le (Nat.pow_le_pow_right (by decide) hj))⟩
  calc _ ≤ _ := card_le_card sub
       _ = (H+1)*2^H := by simp
       _ ≤ (2^H)*(2^H) := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n:=H))
       _ = _ := by rw [←pow_add];congr 1;omega

/-- The rational root of each affine row is distinct even across levels:
its denominator in lowest terms is exactly 2 to the depth. -/
theorem distinct_rows {u v : Node} (ne : u≠v) :
    slope u*shift v≠slope v*shift u := by
  rcases u with ⟨h,i⟩
  rcases v with ⟨k,j⟩
  intro eq
  change 2^h*(2*j+1)=2^k*(2*i+1) at eq
  have no (h k i j : ℕ) (lt : h<k) : 2^h*(2*j+1)≠2^k*(2*i+1) := by
    intro bad
    obtain ⟨d,hd⟩ : ∃ d,k=h+(d+1) := ⟨k-h-1,by omega⟩
    rw [hd,pow_add,Nat.mul_assoc] at bad
    have hh := Nat.eq_of_mul_eq_mul_left (by positivity : 0<(2:ℕ)^h) bad
    rw [pow_succ,show 2^d*2*(2*i+1)=2*(2^d*(2*i+1)) by ring] at hh
    omega
  rcases lt_trichotomy h k with lt | rfl | lt
  · exact no _ _ _ _ lt eq
  · have := Nat.eq_of_mul_eq_mul_left (by positivity : 0<(2:ℕ)^h) eq
    exact ne (Prod.ext rfl (by omega))
  · exact no _ _ _ _ lt eq.symm

def spine (first : Bool) (h : ℕ) : Node := (h,if first then 2^h-1 else 0)

theorem spine_valid (first : Bool) (h : ℕ) : Valid (spine first h) := by
  have hp : 0<(2:ℕ)^h := by positivity
  cases first <;> simp [Valid,spine]

theorem spine_value (first : Bool) (n h : ℕ) :
    value n (spine first h) = if first then firstKindTerm (n+1) h else secondKindTerm (n+1) h := by
  cases first <;> simp only [spine,value,slope,shift,Bool.false_eq_true,if_false,if_true]
  · change 2^h*n+1=secondKindTerm (n+1) h
    induction h with
    | zero => simp [secondKindTerm]
    | succ h ih => rw [secondKindTerm,←ih,pow_succ,show 2^h*2*n=2*(2^h*n) by ring];omega
  · induction h with
    | zero => simp [firstKindTerm]
    | succ h ih =>
      rw [firstKindTerm,←ih,pow_succ]
      have pos : 0<(2:ℕ)^h := by positivity
      nlinarith [show 2^h-1+1=2^h by omega,show 2^h*2-1+1=2^h*2 by omega]

def walk (p : ℕ) : List Bool → ℕ
  | [] => p
  | b::bs => walk (if b then 2*p+1 else 2*p-1) bs

/-- The path is encoded from the first choice to the last. -/
def bits (bs : List Bool) : ℕ := bs.foldl (fun i b => 2*i+(if b then 1 else 0)) 0

theorem walk_from_node (n : ℕ) (u : Node) (bs : List Bool) :
    walk (value n u) bs=value n (u.1+bs.length,bs.foldl (fun i b => 2*i+(if b then 1 else 0)) u.2) := by
  induction bs generalizing u with
  | nil => simp [walk]
  | cons b bs ih =>
    let v : Node := (u.1+1,2*u.2+(if b then 1 else 0))
    have step : (if b then 2*value n u+1 else 2*value n u-1)=value n v := by
      cases b <;> simp [v,value,slope,shift,pow_succ,show 2^u.1*2*n=2*(2^u.1*n) by ring] <;> omega
    rw [walk,step,ih]
    simp [v,Nat.add_comm,Nat.add_left_comm]

theorem walk_value (n : ℕ) (bs : List Bool) : walk (n+1) bs=value n (bs.length,bits bs) := by
  simpa [value,slope,shift,bits] using walk_from_node n (0,0) bs

#print axioms distinct_rows
#print axioms walk_value
end CunninghamChain.Branching
