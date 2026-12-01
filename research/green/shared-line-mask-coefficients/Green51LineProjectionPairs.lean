import Green51SeedPlaneLines

/-! # Off-diagonal pairs in a projection of a prescribed omission set -/

open scoped Pointwise

open Finset
open scoped Classical BigOperators

namespace Green51LineProjection

variable {H K : Type*} [DecidableEq H] [Field K] [DecidableEq K] [Fintype K]

def slope (z : (H × (K × K)) × (H × (K × K))) : K :=
  (z.1.2.2-z.2.2.2)/(z.1.2.1-z.2.2.1)

def project (s : K) (z : H × (K × K)) : H × K :=
  (z.1,z.2.2-s*z.2.1)

def collisions (D : Finset (H × (K × K))) (s : K) : ℕ :=
  (D.offDiag.filter fun z => slope z=s).card

theorem total_collisions (D : Finset (H × (K × K))) :
    ∑ s : K,collisions D s = D.offDiag.card := by
  classical
  simp only [collisions,card_filter]
  rw [sum_comm]
  simp

theorem slope_of_projection {s : K} {a b : H × (K × K)} (ne : a ≠ b)
    (h : project s a=project s b) : slope (a,b)=s := by
  rcases a with ⟨u,x,y⟩
  rcases b with ⟨v,z,w⟩
  change (u,y-s*x)=(v,w-s*z) at h
  have top : u=v := congrArg Prod.fst h
  have row : y-s*x=w-s*z := congrArg Prod.snd h
  subst v
  have diff : x ≠ z := by
    rintro rfl
    have same : y=w := by
      calc y = (y-s*x)+s*x := (sub_add_cancel _ _).symm
           _ = (w-s*x)+s*x := congrArg (fun a : K => a+s*x) row
           _ = w := sub_add_cancel _ _
    exact ne (by rw [same])
  change (y-w)/(x-z)=s
  apply (div_eq_iff (sub_ne_zero.mpr diff)).mpr
  linear_combination row

theorem fibre_pairs_le (D : Finset (H × (K × K))) (s : K) (v : H × K) :
    ((D.filter fun z => project s z=v).offDiag).card ≤ collisions D s := by
  apply card_le_card
  intro ab hb
  obtain ⟨ha,hb,ne⟩ := mem_offDiag.mp hb
  obtain ⟨a,pa⟩ := mem_filter.mp ha
  obtain ⟨b,pb⟩ := mem_filter.mp hb
  exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨a,b,ne⟩,slope_of_projection ne (pa.trans pb.symm)⟩

end Green51LineProjection

#print axioms Green51LineProjection.total_collisions
#print axioms Green51LineProjection.slope_of_projection
#print axioms Green51LineProjection.fibre_pairs_le
