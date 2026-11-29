import Erdos478CentralWindowMarks

/-! # Actual factorials at the seven exceptional positions -/
namespace Erdos478.CentralWindows
open Finset
open scoped Classical
noncomputable section

def coreIndex (p : ℕ) : Fin 7 → ℕ :=
  ![1,p-1,2,p-3,middle p,middle p+1,middle p-1]

def largeIndex (p : ℕ) (b : Branch) (k : ℕ) : ℕ :=
  match b with
  | .front => k+3
  | .back => p-1-(k+3)
  | .right => middle p+(k+2)
  | .left => middle p-(k+2)

def index (p : ℕ) : Mark → ℕ := Sum.elim (coreIndex p) (Function.uncurry (largeIndex p))
def value (p : ℕ) (x : Mark) : ZMod p := (index p x).factorial

def coreScaled (p : ℕ) : Fin 7 → ZMod p :=
  ![1,-1,2,-1,phase p,phase p,-(2*phase p)]

variable {p : ℕ} [Fact p.Prime]

theorem core_read (odd : p%2=1) (hp : 3<p) (i : Fin 7) :
    (corePair i).2*value p (.inl i)=coreScaled p i := by
  have dp := double_middle odd
  have e := ParityProducts.reflected_factorials (p:=p) 2 (by omega)
  have r := right_coordinates (p:=p) odd 1
  have l := left_coordinates (p:=p) odd (j:=1) (by omega)
  have h : p-1-2=p-3 := by omega
  rw [h] at e
  fin_cases i
  · norm_num [value,index,coreIndex,corePair,coreScaled]
  · simp [value,index,coreIndex,corePair,coreScaled,ZMod.wilsons_lemma]
  · norm_num [value,index,coreIndex,corePair,coreScaled,Nat.factorial]
  · norm_num [value,index,coreIndex,corePair,coreScaled,Nat.factorial] at e ⊢;exact e
  · simp [value,index,coreIndex,corePair,coreScaled,phase]
  · simpa [value,index,coreIndex,corePair,coreScaled,oddProduct,mul_comm] using r
  · simpa [value,index,coreIndex,corePair,coreScaled,oddProduct,mul_comm] using l

theorem same_core {i j : Fin 7} (odd : p%2=1) (hp : 3<p) (a : i∈coreKeep p) (b : j∈coreKeep p)
    (mag : corePair i=corePair j) (eq : value p (.inl i)=value p (.inl j)) : i=j := by
  have scale : coreScaled p i=coreScaled p j := by rw [←core_read odd hp,←core_read odd hp,mag,eq]
  have two : (2:ZMod p)≠0 := by
    intro z
    have dv := (ZMod.natCast_eq_zero_iff 2 p).mp z
    have := Nat.le_of_dvd (by decide : 0<2) dv;omega
  have sign : (1:ZMod p)≠ -1 := fun z => two (by linear_combination z)
  have twice (z : ZMod p) (e : (2:ZMod p)= -(2*z)) : z= -1 := by
    have h : 2*(z+1)=0 := by linear_combination e
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h).resolve_left two)
  by_contra ne
  have pairs : ∀ i j : Fin 7,i≠j → corePair i=corePair j →
    (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) ∨ (i=0 ∧ j=4) ∨ (i=4 ∧ j=0) ∨
    (i=1 ∧ j=4) ∨ (i=4 ∧ j=1) ∨ (i=2 ∧ j=6) ∨ (i=6 ∧ j=2) ∨ (i=3 ∧ j=5) ∨ (i=5 ∧ j=3) := by decide +kernel
  have k4 (h : (4:Fin 7)∈coreKeep p) : phase p≠ -1 ∧ phase p≠1 := by
    unfold coreKeep at h
    split_ifs at h <;> first | exact False.elim ((by decide : (4:Fin 7)∉{0,1,2,3}) h) | exact False.elim ((by decide : (4:Fin 7)∉{0,1,2,3,5,6}) h) | tauto
  have k56 (h : (5:Fin 7)∈coreKeep p ∨ (6:Fin 7)∈coreKeep p) : phase p≠ -1 := by
    intro z;rw [coreKeep,if_pos z] at h
    exact (by decide : ¬((5:Fin 7)∈({0,1,2,3}:Finset (Fin 7)) ∨ (6:Fin 7)∈({0,1,2,3}:Finset (Fin 7)))) h
  rcases pairs i j ne mag with h|h|h|h|h|h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h
  · exact sign scale
  · exact sign scale.symm
  · exact (k4 b).2 scale.symm
  · exact (k4 a).2 scale
  · exact (k4 b).1 scale.symm
  · exact (k4 a).1 scale
  · exact k56 (Or.inr b) (twice _ scale)
  · exact k56 (Or.inr a) (twice _ scale.symm)
  · exact k56 (Or.inl b) scale.symm
  · exact k56 (Or.inl a) scale

#print axioms core_read
#print axioms same_core
end
end Erdos478.CentralWindows
