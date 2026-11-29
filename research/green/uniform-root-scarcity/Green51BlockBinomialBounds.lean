import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-! # Binomial comparisons by repeating blocks or choosing one point per pair -/

open scoped Pointwise

namespace Green51RootScarcity
open Finset
open scoped Classical

theorem choose_scale (a m d : ℕ) (ha : 0< a) : m.choose d≤(a*m).choose (a*d) := by
  let src := (univ : Finset (Fin m)).powersetCard d
  let dst := (univ : Finset (Fin a×Fin m)).powersetCard (a*d)
  let f (D : Finset (Fin m)) := (univ : Finset (Fin a))×ˢD
  have b : src.card≤ dst.card := by
    apply card_le_card_of_injOn f
    · intro D h
      exact mem_powersetCard.mpr ⟨subset_univ _,by simp [f,(mem_powersetCard.mp h).2]⟩
    · intro D _ E _ eq
      ext x
      have same : (⟨0,ha⟩,x)∈f D ↔ ((⟨0,ha⟩:Fin a),x)∈f E := by rw [eq]
      simpa [f] using same
  simpa [src,dst,Fintype.card_prod] using b

theorem paired_choices (n d : ℕ) (hd : 2*d≤ n) : 2^d≤ n.choose d := by
  let dst := (univ : Finset (Fin d×Bool)).powersetCard d
  let f (x : Fin d→Bool) := (univ : Finset (Fin d)).image fun i => (i,x i)
  have size : (univ : Finset (Fin d→Bool)).card≤ dst.card := by
    apply card_le_card_of_injOn f
    · intro x _
      refine mem_powersetCard.mpr ⟨subset_univ _,?_⟩
      dsimp only [f]
      rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]; simp
    · intro x _ y _ eq
      funext i
      have h : (i,x i)∈f y := eq ▸ mem_image.mpr ⟨i,mem_univ _,rfl⟩
      obtain ⟨j,_,pair⟩ := mem_image.mp h
      obtain rfl := congrArg Prod.fst pair
      exact (congrArg Prod.snd pair).symm
  have base : 2^d≤(2*d).choose d := by simpa [dst,Fintype.card_prod,Nat.mul_comm] using size
  exact base.trans (Nat.choose_le_choose d hd)

theorem half_monotone {n a b : ℕ} (ab : a≤ b) (hb : b≤ n/2) : n.choose a≤ n.choose b := by
  induction b, ab using Nat.le_induction with
  | base => exact le_rfl
  | succ b h ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

end Green51RootScarcity

#print axioms Green51RootScarcity.choose_scale
#print axioms Green51RootScarcity.paired_choices
#print axioms Green51RootScarcity.half_monotone
