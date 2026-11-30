import HosoyaCoincidencePrimeWeights

/-! Quadratic collision count of a finite set with a prescribed residue capacity. -/
namespace Arxiv.«2211.10788».HosoyaLargerSieve
open Finset
open scoped Classical
noncomputable section

def residueCount (S : Finset ℕ) (p : ℕ) : ℕ := (S.image fun u : ℕ => (u:ZMod p)).card
def collisions (S : Finset ℕ) (p : ℕ) : ℝ := ∑ u∈S,∑ v∈S,matched p u v

theorem collision_lower (S : Finset ℕ) (p : ℕ) :
    (S.card:ℝ)^2≤residueCount S p*collisions S p := by
  let f := fun u : ℕ => (u:ZMod p)
  let T := S.image f
  let cells := fun r => S.filter fun u => f u=r
  let w := fun r => ((cells r).card:ℝ)
  have maps : ∀ u∈S,f u∈T := fun u hu => mem_image_of_mem f hu
  have first : (S.card:ℝ)=∑ r∈T,w r := by
    dsimp only [w,cells]
    rw [←Nat.cast_sum]
    exact_mod_cast (card_eq_sum_card_fiberwise maps)
  have row (r : ZMod p) : w r^2=∑ u∈cells r,w (f u) := by
    rw [sum_congr rfl (g:=fun _ => w r) (fun u hu => by rw [(mem_filter.mp hu).2])]
    simp [w,pow_two]
  have atCell (u : ℕ) : w (f u)=∑ v∈S,matched p u v := by
    dsimp [w,cells,f]
    rw [card_filter,Nat.cast_sum]
    apply sum_congr rfl
    intro v _
    by_cases e : u ≡ v [MOD p]
    · have cast : (v:ZMod p)=u := (ZMod.natCast_eq_natCast_iff _ _ _).mpr e.symm
      simp [matched,e,cast]
    · have cast : (v:ZMod p)≠u := fun h => e ((ZMod.natCast_eq_natCast_iff _ _ _).mp h).symm
      simp [matched,e,cast]
  have second : (∑ r∈T,w r^2)=collisions S p := by
    simp_rw [row]
    change (∑ r∈T,∑ u∈S with f u=r,w (f u))=_
    rw [sum_fiberwise_of_maps_to maps]
    exact sum_congr rfl fun u _ => atCell u
  have cs := sq_sum_le_card_mul_sum_sq (s:=T) (f:=w)
  rw [←first,second] at cs
  simpa only [residueCount,T,f] using cs

#print axioms collision_lower
end
end Arxiv.«2211.10788».HosoyaLargerSieve
