import Green21DyadicForbiddenGaps

/-! # A single colouring of all order levels for the integer equation -/

namespace Green21InfiniteOrderColouring

open Finset Green21DyadicForbiddenGaps

theorem missing (D : Finset ℕ) (f : ℕ → Fin (D.card+1)) : ∃ a, a∉D.image f := by
  by_contra! all
  have eq := eq_univ_of_forall all
  have card : (D.image f).card ≤ D.card := card_image_le
  rw [eq,card_univ,Fintype.card_fin] at card
  omega

noncomputable def next (D : Finset ℕ) (n : ℕ)
    (prior : (j : ℕ) → j<n → Fin (D.card+1)) : Fin (D.card+1) :=
  Classical.choose (missing D (fun d => if h : n-d<n then prior _ h else 0))

noncomputable def colour (D : Finset ℕ) (n : ℕ) : Fin (D.card+1) :=
  Nat.strongRecOn n (next D)

theorem gap {D : Finset ℕ} {u v : ℕ} (lt : u<v) (hd : v-u∈D) : colour D u≠colour D v := by
  have step : colour D v = next D v (fun m _ => colour D m) := Nat.strongRecOn_eq _ _
  rw [step]
  intro eq
  have fresh := Classical.choose_spec (missing D
    (fun d => if h : v-d<v then (fun (m : ℕ) (_ : m<v) => colour D m) _ h else 0))
  apply fresh
  refine mem_image.mpr ⟨v-u,hd,?_⟩
  simpa [Nat.sub_sub_self lt.le,lt,next] using eq

theorem separates (S : Finset ℕ) {u v a b : ℕ} (ha : a∈S) (hb : b∈S)
    (same : colour (differences S) u=colour (differences S) v) (eq : u+a=v+b) : u=v := by
  rcases lt_trichotomy u v with h|h|h
  · exfalso
    apply gap h _ same
    exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,by dsimp; omega⟩
  · exact h
  · exfalso
    apply gap h _ same.symm
    exact mem_image.mpr ⟨(b,a),mem_product.mpr ⟨hb,ha⟩,by dsimp; omega⟩

end Green21InfiniteOrderColouring

#print axioms Green21InfiniteOrderColouring.separates
