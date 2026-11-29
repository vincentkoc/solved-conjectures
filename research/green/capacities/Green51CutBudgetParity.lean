import Green53ParityThresholds

/-! # Appending the parity of a binary word -/

namespace Green51CutCapacity
open Finset Green53ParityThreshold
open scoped Classical
variable {I:Type*} [Fintype I]
def misses (x y:I → F) : ℕ := (univ.filter (fun i => x i=y i)).card

def withParity (x:I → F) : Option I → F
  | none => ∑ i,x i
  | some i => x i

theorem misses_parity (x y:I → F) :
    ((Fintype.card I:F) : F)=(misses x y: F)+(∑ i,x i)+(∑ i,y i) := by
  classical
  have single : ∀ u v:F,(if u=v then (1:F) else 0)+u+v=1 := by decide
  have eq := sum_congr (s₁:=(univ:Finset I)) (s₂:=univ) rfl (fun i _ => single (x i) (y i))
  have count : (∑ i:I,if x i=y i then (1:F) else 0)=(misses x y:F) := by
    rw [←sum_filter];simp [misses]
  rw [sum_add_distrib,sum_add_distrib,count,sum_const,card_univ,nsmul_eq_mul,mul_one] at eq
  exact eq.symm

theorem misses_sum (u v:I → F) : misses u v=∑ i:I,if u i=v i then (1:ℕ) else 0 := by
  rw [←sum_filter];simp [misses]

theorem withParity_misses (x y:I → F) : misses (withParity x) (withParity y)=
    misses x y+(if (∑ i,x i)=(∑ i,y i) then 1 else 0) := by
  classical
  rw [misses_sum,Fintype.sum_option,misses_sum]
  simp only [withParity,add_comm]
  congr 1 <;> first | (split_ifs <;> rfl) | (apply sum_congr rfl; intro i _; split_ifs <;> rfl)

theorem append_budget {b:ℕ} (x y:I → F) (tight:misses x y≤b) (different:Fintype.card I%2≠b%2) :
    misses (withParity x) (withParity y)≤b := by
  rw [withParity_misses]
  split_ifs with eq
  · have par := misses_parity x y
    rw [eq,add_assoc,ZModModule.add_self,add_zero] at par
    have mod := (ZMod.natCast_eq_natCast_iff _ _ _).mp par
    change Fintype.card I%2=misses x y%2 at mod
    omega
  · omega
end Green51CutCapacity

#print axioms Green51CutCapacity.misses
#print axioms Green51CutCapacity.withParity
#print axioms Green51CutCapacity.misses_parity
#print axioms Green51CutCapacity.misses_sum
#print axioms Green51CutCapacity.withParity_misses
#print axioms Green51CutCapacity.append_budget
