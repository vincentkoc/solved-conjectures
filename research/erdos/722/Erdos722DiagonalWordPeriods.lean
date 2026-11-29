import Erdos722DiagonalPeriodSpaces
import Erdos722GraphPeriodTransport

/-! # Translation periods of a Latin cube in the maximal filling's coordinates -/
namespace Erdos722.DiagonalPeriods

open FourPoint LatinFillings PathTransport EditSpectrum IndexTwoMotions
open FourSymbolTranslations (symbolDirection)
open Finset
noncomputable section

def wordDirections (v : Word) : S × S × S :=
  (symbolDirection (v 0),symbolDirection (v 1),symbolDirection (v 2))

def differences (i j k : S) : S × S := (i ^^^ j,i ^^^ k)

theorem period_common (q : Quasigroup) (v : Word) :
    Period q v ↔ Common q.val (wordDirections v) := by
  let t : Assignment := ![v 0,v 1,v 2,total v]
  have zero : ∑ i,t i=0 := by
    rw [Fin.sum_univ_four]
    change total v+total v=0
    exact fibre_double _
  have words : inputs t=v := by funext i; fin_cases i <;> rfl
  rw [← words]
  exact (fixed_period zero q).symm.trans (common_iff_fixed q t zero).symm

theorem diagonal_iff (q : Quasigroup) :
    Diagonal q.val ↔ ∀ w : Fibre, Period q (fun _ => w) := by
  have triple (t : S) : (t ^^^ t) ^^^ t = t := by rw [Fin.xor_self,Fin.xor_comm,Fin.xor_zero]
  constructor
  · intro h w
    rw [period_common]
    intro x y z
    simpa only [wordDirections,triple] using h x y z (symbolDirection w)
  · intro h x y z t
    obtain ⟨w,rfl⟩ := symbolDirection.surjective t
    have eq := (period_common q _).mp (h w) x y z
    simpa only [wordDirections,triple] using eq

private theorem rearrange : ∀ a b i j : S, (b ^^^ j) ^^^ (a ^^^ i) = (b ^^^ a) ^^^ (i ^^^ j) :=
  by decide +kernel

private theorem strip : ∀ a i j k u v : S,
    ((a ^^^ i) ^^^ u = (a ^^^ v) ^^^ ((i ^^^ j) ^^^ k)) ↔ u = v ^^^ ((i ^^^ j) ^^^ (i ^^^ k)) :=
  by decide +kernel

private theorem shift : ∀ x y i j u v : S,
    ((u ^^^ (x ^^^ i)) ^^^ (y ^^^ j) = (v ^^^ x) ^^^ y) ↔ u = v ^^^ (i ^^^ j) :=
  by decide +kernel

theorem common_square (f : SquareTable) (i j k : S) :
    Common (fromSquare f) (i,j,k) ↔ differences i j k ∈ periods f := by
  rw [DiagonalPeriods.periods,Finset.mem_filter]
  simp only [Common,fromSquare,mem_univ,true_and,difference,differences]
  simp_rw [rearrange _ _ i j,rearrange _ _ i k,strip,shift]
  exact ⟨fun h x y => by simpa only [Fin.xor_zero] using h 0 x y,
    fun h x y z => h (y ^^^ x) (z ^^^ x)⟩

theorem word_period_iff (q : Quasigroup) (h : Diagonal q.val) (v : Word) :
    Period q v ↔ differences (symbolDirection (v 0)) (symbolDirection (v 1)) (symbolDirection (v 2))
      ∈ periods (q.val 0) := by
  rw [period_common]
  exact (congrArg (fun l => Common l (wordDirections v)) (recover q.val h).symm).to_iff.trans
    (common_square ..)

#print axioms word_period_iff
#print axioms diagonal_iff

end
end Erdos722.DiagonalPeriods
