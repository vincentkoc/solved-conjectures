import Green51SquareEdgeColors
import Green51CosetFunctionSamples
import Green51GraphDirectionInputs

/-! # Exact joint avoidance across distinct input directions -/

open scoped Pointwise

open Finset Green51TypicalGraphDoubles
namespace Green51GraphDoubleCovariance
open scoped Classical
local notation "F" => ZMod 2
local notation "Z" => F×F
variable {X Y : Type*} [Fintype X] [AddCommGroup X] [Module F X]
  [Fintype Y] [AddCommGroup Y] [Module F Y] [DecidableEq Y]

noncomputable def joint_misses (a b : X) (u v : Y) : Finset (X→Y) :=
  univ.filter fun f => u∉row_values f a ∧ v∉row_values f b

theorem no_value (f : X→Y) (a : X) (u : Y) :
    u∉row_values f a ↔ ∀ x, f x+f (x+a)≠u := by simp [row_values]

theorem square_local {K : Type*} [AddCommGroup K] [Module F K] (e : (K×Z) ≃ₗ[F] X)
    {a b : X} (ha : e (0,(1,0))=a) (hb : e (0,(0,1))=b) (f : X→Y) (u v : Y) :
    f∈joint_misses a b u v ↔ ∀ i z, f (e (i,z))+f (e (i,z+(1,0)))≠u ∧
        f (e (i,z))+f (e (i,z+(0,1)))≠v := by
  have step (i : K) (z h : Z) : e (i,z+h)=e (i,z)+e (0,h) := by
    rw [←map_add]
    simp
  simp only [joint_misses,mem_filter,mem_univ,true_and,no_value,step,ha,hb]
  refine ⟨fun h i z => ⟨h.1 _,h.2 _⟩,fun h => ⟨?_,?_⟩⟩
  · intro x;obtain ⟨⟨i,z⟩,rfl⟩ := e.surjective x;exact (h i z).1
  · intro x;obtain ⟨⟨i,z⟩,rfl⟩ := e.surjective x;exact (h i z).2

theorem joint_count {a b : X} (ha : a≠0) (hb : b≠0) (ne : a≠b) (u v : Y) :
    (joint_misses a b u v).card=(proper_squares Y).card^(Fintype.card X/4) := by
  classical
  obtain ⟨K,e,ea,eb⟩ := square_chart ha hb ne
  let R : Finset (Z→Y) := univ.filter fun g => ∀ z, g z+g (z+(1,0))≠u ∧ g z+g (z+(0,1))≠v
  let perm := Green51RectangularGraphFlats.restrict_cube (Y:=Y) e.toEquiv
  let T := joint_misses a b u v
  have good (f : X→Y) : f∈T ↔ ∀ i, perm f i∈R := by
    simp only [R,mem_filter,mem_univ,true_and]
    exact square_local e ea eb f u v
  let E : ↥T ≃ (K→↥R) :=
    { toFun f i := ⟨perm f.val i,(good f.val).mp f.property i⟩
      invFun g := ⟨perm.symm (fun i => (g i).val),(good _).mpr (fun i => by simp)⟩
      left_inv f := Subtype.ext (perm.symm_apply_apply _)
      right_inv g := by funext i;apply Subtype.ext;exact congrFun (perm.apply_symm_apply _) i }
  have n := Fintype.card_congr e.toEquiv
  have sz : Fintype.card K*4=Fintype.card X := by simpa [Fintype.card_prod] using n
  have exponent : Fintype.card X/4=Fintype.card K := by omega
  have h := Fintype.card_congr E
  simpa only [T,Fintype.card_coe,Fintype.card_fun,R,shifted_square_count,exponent] using h

end Green51GraphDoubleCovariance

#print axioms Green51GraphDoubleCovariance.joint_misses
#print axioms Green51GraphDoubleCovariance.no_value
#print axioms Green51GraphDoubleCovariance.square_local
#print axioms Green51GraphDoubleCovariance.joint_count
