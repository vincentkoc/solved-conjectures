import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

/-! # Equal-value pairs before and after recording a finite label -/
namespace Erdos478.ModularDecoding
open Finset
noncomputable section
variable {X V C : Type*} [DecidableEq V] [DecidableEq C]

/-- Ordered pairs of inputs with the same observation, including the diagonal. -/
def agreement (I : Finset X) (f : X → V) :=
  (I ×ˢ I).filter fun e => f e.1=f e.2

theorem agreement_sum (I : Finset X) (f : X → V) (S : Finset V)
    (cover : ∀ x∈I,f x∈S) :
    (agreement I f).card=∑ a∈S,(I.filter fun x => f x=a).card^2 := by
  have maps (e : X × X) (he : e∈agreement I f) : f e.1∈S :=
    cover _ (mem_product.mp (mem_filter.mp he).1).1
  rw [card_eq_sum_card_fiberwise maps]
  refine sum_congr rfl fun a _ => ?_
  let B := I.filter fun x => f x=a
  have eq : (agreement I f).filter (fun e => f e.1=a)=B ×ˢ B := by
    ext ⟨x,y⟩
    simp only [agreement,B,mem_filter,mem_product]
    constructor
    · rintro ⟨⟨⟨hx,hy⟩,eq⟩,ha⟩
      exact ⟨⟨hx,ha⟩,hy,eq.symm.trans ha⟩
    · rintro ⟨⟨hx,ha⟩,hy,hb⟩
      exact ⟨⟨⟨hx,hy⟩,ha.trans hb.symm⟩,ha⟩
  rw [eq,card_product,pow_two]

/-- Splitting the domain by a label with at most |S| values costs at most |S| in pair energy. -/
theorem bucket_energy (I : Finset X) (f : X → V) (g : X → C) (S : Finset C)
    (cover : ∀ x∈I,g x∈S) :
    (agreement I f).card≤S.card*(agreement I (fun x => (f x,g x))).card := by
  let A := I.image f
  have fmap (x : X) (hx : x∈I) : f x∈A := mem_image_of_mem _ hx
  have both (x : X) (hx : x∈I) : (f x,g x)∈A ×ˢ S :=
    mem_product.mpr ⟨fmap x hx,cover x hx⟩
  rw [agreement_sum I f A fmap,agreement_sum I _ _ both,sum_product,mul_sum]
  refine sum_le_sum fun a _ => ?_
  let B := I.filter fun x => f x=a
  have maps (x : X) (hx : x∈B) : g x∈S := cover _ (mem_filter.mp hx).1
  have total := card_eq_sum_card_fiberwise maps
  have cs := sum_mul_sq_le_sq_mul_sq (R:=ℕ) S (fun _ => 1)
    (fun c => (B.filter (fun x => g x=c)).card)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,←total] at cs
  convert cs using 1
  congr 1
  apply sum_congr rfl
  intro c _
  congr 2
  ext x
  simp [B,and_assoc]

#print axioms agreement_sum
#print axioms bucket_energy
end
end Erdos478.ModularDecoding
