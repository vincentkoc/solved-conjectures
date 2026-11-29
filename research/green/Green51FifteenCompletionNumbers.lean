import Green51FifteenChildTable
import Green51CompletionIncidences

/-! # Exact completion counts in the fifteen-point affine orbits -/

open Finset Green50Downsets Green51TenDimensions Green51SixteenSites Green51SixteenOrbits
open Green51FifteenModels
open scoped Classical
namespace Green51CompletionNumbers
local notation "V" => Cube 11
local notation "F" => ZMod 2

theorem children_card_image (A : Finset V) (g : V ≃ₗ[F] V) (t : V) (d : ℕ) :
    (children A d).card=(children (A.image (fun y => g y+t)) d).card := by
  let f (x : V) := g x+t
  have inj : Function.Injective f := fun _ _ eq => g.injective (add_right_cancel eq)
  have key (x : V) : f x∈children (A.image f) d ↔ x∈children A d := by
    simp only [children,mem_filter,←image_insert]
    rw [mem_extensions_image,←extension_count_image]
  apply card_bij (fun x _ => f x)
  · intro x hx;exact (key x).mpr hx
  · intro _ _ _ _ eq;exact inj eq
  · intro y hy
    obtain ⟨x,hx⟩ := g.surjective (y-t)
    have eq : f x=y := by simp [f,hx]
    exact ⟨x,(key x).mp (eq.symm ▸ hy),eq⟩

theorem fifteen_formula {A : Finset V} (n : A.card=15) :
    (completions A).card=56*(children A 28).card+64*(children A 32).card := by
  have eq := count_next A
  let deg (x : V) := (extensions (insert x A)).card
  have each (x : V) (hx : x∈extensions A) :
      (completions (insert x A)).card=(if deg x=28 then 168 else 0)+(if deg x=32 then 192 else 0) := by
    obtain ⟨fresh,ok⟩ := (mem_filter.mp hx).2
    have c : (insert x A).card=16 := by rw [card_insert_of_notMem fresh,n]
    rw [sixteen c]
    rcases Green51SixteenOrbits.classification c ok with ⟨_,v⟩|⟨_,v⟩|⟨_,v⟩ <;> simp [deg,v]
  rw [sum_congr rfl each,sum_add_distrib] at eq
  simp only [n,Nat.reduceSub,sum_ite,sum_const_zero,add_zero,sum_const,nsmul_eq_mul,Nat.cast_id] at eq
  change 3*(completions A).card=(children A 28).card*168+(children A 32).card*192 at eq
  omega

def totalFifteen : Fin 4 → ℕ := ![57344,4480,5184,0]

theorem fifteen {A : Finset V} (n : A.card=15) (safe : ¬∃p,FlatAt A p) :
    ∃i : Fin 4,(extensions A).card=degree i ∧ (completions A).card=totalFifteen i ∧
      ∀j : Fin 3,(children A (![28,32,0] j)).card=childTable i j := by
  obtain ⟨i,⟨g,t,img⟩,deg⟩ := Green51FifteenOrbits.classification n safe
  have transfer (j : Fin 3) : (children A (![28,32,0] j)).card=childTable i j := by
    rw [←img,←children_card_image];exact representative_children i j
  have a : (children A 28).card=childTable i 0 := transfer 0
  have b : (children A 32).card=childTable i 1 := transfer 1
  refine ⟨i,deg,?_,transfer⟩
  rw [fifteen_formula n,a,b]
  fin_cases i <;> decide

end Green51CompletionNumbers
#print axioms Green51CompletionNumbers.fifteen
