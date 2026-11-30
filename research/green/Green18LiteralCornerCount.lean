import Green18TranslatedCornerFibres
import FormalConjectures.GreensOpenProblems.«18»

/-! # Recovering Green's nonidentity naive corner count -/

namespace Green18LiteralCornerCount

open Finset Fintype Green18CentralizerAverages Green18FiniteIndicatorMeans
open Green18TranslatedCornerFibres

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

def corners (A : Finset (G × G)) := univ.filter (fun t : G × G × G =>
  (t.1,t.2.1) ∈ A ∧ (t.2.2*t.1,t.2.1) ∈ A ∧ (t.1,t.2.2*t.2.1) ∈ A)

theorem split (A : Finset (G × G)) : (corners A).card = Green18.numNaiveCorners A + A.card := by
  classical
  let zero := A.map (⟨fun v => (v.1,v.2,(1:G)),fun _ _ h => congrArg (fun t : G × G × G => (t.1,t.2.1)) h⟩ : _ ↪ _)
  have he : (corners A).filter (fun v => v.2.2=1) = zero := by
    ext ⟨x,y,g⟩
    constructor
    · intro h
      obtain ⟨hh,hg⟩ := mem_filter.mp h
      change g=1 at hg
      subst g
      exact mem_map.mpr ⟨(x,y),(mem_filter.mp hh).2.1,rfl⟩
    · intro h
      obtain ⟨⟨u,v⟩,hu,eq⟩ := mem_map.mp h
      change (u,v,(1:G))=(x,y,g) at eq
      cases eq
      simpa [corners] using hu
  have hn : ((corners A).filter (fun t => t.2.2 ≠ 1)).card = Green18.numNaiveCorners A := by
    unfold Green18.numNaiveCorners
    congr 1
    ext t
    simp [corners,and_comm]
  have h := Finset.card_filter_add_card_filter_not (s := corners A) (p := fun t => t.2.2=1)
  rw [he,hn,card_map] at h
  omega

theorem frequency_eq (A : Finset (G × G)) :
    (∑ g, frequency A g) * (card G:ℝ)^2 = (Green18.numNaiveCorners A:ℝ) + A.card := by
  classical
  let F (x y g : G) := bit ((x,y)∈A ∧ (g*x,y)∈A ∧ (x,g*y)∈A)
  have sum_eq : (∑ g, ∑ s : G × G, rooted A g s) = ((corners A).card:ℝ) := by
    calc
      _ = ∑ g, ∑ x, ∑ y, F x y g := by simp only [F,rooted,Fintype.sum_prod_type]
      _ = ∑ x, ∑ y, ∑ g, F x y g := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
      _ = ∑ t : G × G × G, F t.1 t.2.1 t.2.2 := by simp only [Fintype.sum_prod_type]
      _ = _ := sum_bit _
  simp only [frequency,mean,←sum_div,Fintype.card_prod,Nat.cast_mul,sum_eq,split,Nat.cast_add,sq]
  field_simp

end Green18LiteralCornerCount

#print axioms Green18LiteralCornerCount.frequency_eq
