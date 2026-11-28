import Erdos722LatinShiftSeparation

/-! # At most a third of the local Latin fillings admit a specified nonzero translation -/
namespace Erdos722.PathTransport
open Equiv FourPoint LatinFillings
open scoped Classical
noncomputable section

private theorem choice_move (x : Fibre) (hx : x≠0) (a : Direction) :
    move (Equiv.swap (direction x) a) x=vector a := by
  have vx : vector (direction x)=x := (show ∀ u : Fibre, u≠0 → vector (direction u)=u by decide +kernel) x hx
  calc
    _ = move (Equiv.swap (direction x) a) (vector (direction x)) := congrArg _ vx.symm
    _ = _ := by rw [move_vector,Equiv.swap_apply_left]

/-- Vary only the linear frame of a moved coordinate. The three conjugate shifts
have disjoint fixed sets because a Latin graph completes that coordinate uniquely. -/
theorem fixed_cube_bound (t : Assignment) (nonzero : t≠0) :
    3*Nat.card {q : Quasigroup // fixedBy t q} ≤ 55296 := by
  obtain ⟨i,hi⟩ : ∃ i, t i≠0 := by
    by_contra! h
    exact nonzero (funext h)
  let c (a : Direction) (j : Symbol) : Colour := if j=i then Equiv.swap (direction (t i)) a else 1
  let f (z : Direction × {q : Quasigroup // fixedBy t q}) := relabelFrame (c z.1) z.2.val
  have inj : Function.Injective f := by
    rintro ⟨a,q⟩ ⟨b,r⟩ eq
    change relabelFrame (c a) q.val=relabelFrame (c b) r.val at eq
    have h1 := rotated_fixed (c a) q.prop
    have h2 := rotated_fixed (c b) r.prop
    rw [← eq] at h2
    have dir := fixed_direction_unique _ i h1 h2 (fun j hj => by simp [c,hj])
    simp only [c,if_pos rfl,choice_move _ hi] at dir
    have ab := congrArg direction dir
    simp only [direction_vector] at ab
    subst b
    exact Prod.ext rfl (Subtype.ext (frame_injective _ eq))
  have lim := Nat.card_le_card_of_injective f inj
  rwa [Nat.card_prod,Nat.card_fin,latin_cube_count] at lim

#print axioms fixed_cube_bound
end
end Erdos722.PathTransport
