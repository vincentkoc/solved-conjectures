import Erdos722IndexTwoLocalPeriods

/-! # Realizing every local character with a common zero line -/
namespace Erdos722.IndexTwoMotions
open FourPoint LatinFillings PathTransport
open scoped Classical
noncomputable section

def totalHom : Word →+ Fibre where
  toFun := total
  map_zero' := by simp [total]
  map_add' x y := by simp only [total,Pi.add_apply];abel

def bitShift (w : Fibre) : ZMod 2 →+ Fibre where
  toFun z := if z=0 then 0 else w
  map_zero' := by simp
  map_add' := (by decide +kernel :
    ∀ (v : Fibre) (a b : ZMod 2), (if a+b=0 then 0 else v)=(if a=0 then 0 else v)+(if b=0 then 0 else v)) w

def twist (w : Fibre) (χ : Word →+ ZMod 2) : Word →+ Fibre := totalHom+(bitShift w).comp χ

theorem twist_axis {w : Fibre} {χ : Word →+ ZMod 2} (zero : ∀ j : Fin 3,χ (Pi.single j w)=0)
    (j : Fin 3) {u : Fibre} (vanish : twist w χ (Pi.single j u)=0) : u=0 := by
  change total (Pi.single j u)+(if χ (Pi.single j u)=0 then 0 else w)=0 at vanish
  rw [total_single] at vanish
  split at vanish
  · simpa using vanish
  · rename_i nz
    have same : u=w := add_right_cancel (vanish.trans (fibre_double w).symm)
    exact (nz (same ▸ zero j)).elim

private theorem axis_recover (F : Word →+ Fibre) (sep : ∀ j u,F (Pi.single j u)=0 → u=0)
    (j : Fin 3) {x y : Word} (axes : ∀ k≠j,x k=y k) (eq : F x=F y) : x j=y j := by
  have delta : x-y=Pi.single j (x j-y j) := by
    funext k
    by_cases e : k=j
    · subst k;simp
    · simp [Pi.single,Function.update_of_ne e,axes k e]
  have ker : F (x-y)=0 := by rw [map_sub,eq,sub_self]
  rw [delta] at ker
  exact sub_eq_zero.mp (sep _ _ ker)

private def word (x y z : Symbol) : Word := ![symbols.symm x,symbols.symm y,symbols.symm z]

private def symbolTable (F : Word →+ Fibre) : Table := fun x y z => symbols (F (word x y z))

private theorem latin_table (F : Word →+ Fibre) (sep : ∀ j u,F (Pi.single j u)=0 → u=0) :
    Latin (symbolTable F) := by
  refine ⟨?_,?_,?_⟩
  · intro y z a b eq
    apply symbols.symm.injective
    apply axis_recover F sep (0:Fin 3) (x:=word a y z) (y:=word b y z) _ (symbols.injective eq)
    intro k ne
    fin_cases k <;> simp_all [word]
  · intro x z a b eq
    apply symbols.symm.injective
    apply axis_recover F sep (1:Fin 3) (x:=word x a z) (y:=word x b z) _ (symbols.injective eq)
    intro k ne
    fin_cases k <;> simp_all [word]
  · intro x y a b eq
    apply symbols.symm.injective
    apply axis_recover F sep (2:Fin 3) (x:=word x y a) (y:=word x y b) _ (symbols.injective eq)
    intro k ne
    fin_cases k <;> simp_all [word]

theorem realize_character {w : Fibre} (nz : w≠0) (χ : Word →+ ZMod 2)
    (zero : ∀ j : Fin 3,χ (Pi.single j w)=0) : ∃ q : Quasigroup,∀ u,Period q u ↔ χ u=0 := by
  let F := twist w χ
  let q : Quasigroup := ⟨symbolTable F,latin_table F fun j u eq => twist_axis zero j eq⟩
  have entry (x : Word) : value q x=F x := by
    have vec : word (symbols (x 0)) (symbols (x 1)) (symbols (x 2))=x := by
      funext j
      fin_cases j <;> simp [word]
    simpa only [q,symbolTable,value,Equiv.symm_apply_apply] using congrArg F vec
  have diff (x : Word) : defect q x=bitShift w (χ x) := by
    rw [defect,entry]
    change (total x+bitShift w (χ x))+total x=_
    rw [add_right_comm,fibre_double,zero_add]
  refine ⟨q,fun u => ⟨?_,?_⟩⟩
  · intro h
    have eq := h 0
    simp only [zero_add,diff,map_zero] at eq
    by_contra no
    simp [bitShift,no,nz] at eq
  · intro h x
    simp only [diff,map_add,h,add_zero]

#print axioms realize_character
end
end Erdos722.IndexTwoMotions
