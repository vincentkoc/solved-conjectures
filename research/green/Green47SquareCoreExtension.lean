import Green47ProtectedPrimeSquares

/-! Add a missing nonzero square at a specified prime whenever the local
ceiling has room. Only finitely many other primes can obstruct one insertion. -/

namespace Green47SquareCoreExtension

open Finset Green47ProtectedPrimeSquares

def cells (X : Finset ℕ) (p : ℕ) : Finset (ZMod p) := X.image (fun x : ℕ => (x:ZMod p))

def admissible (C : ℕ) (X : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → C < p → (cells X p).card ≤ (p+1)/2

def settled (X : Finset ℕ) (p a : ℕ) : Prop :=
  (a:ZMod p)^2 ∈ cells X p ∨ (p+1)/2 ≤ (cells X p).card

def allowed (E : Finset ℕ) (L y : ℕ) : Prop :=
  y ∈ E ∨ y=1 ∨ ∃ q : ℕ, q.Prime ∧ q ≡ 1 [MOD L] ∧ y=q^2

theorem cells_mono {X Y : Finset ℕ} (sub : X ⊆ Y) (p : ℕ) : cells X p ⊆ cells Y p :=
  image_subset_image sub

theorem settled_mono {X Y : Finset ℕ} (sub : X ⊆ Y) {p a : ℕ} (ok : settled X p a) :
    settled Y p a := ok.imp (fun ha => cells_mono sub p ha) (fun h => h.trans (card_le_card (cells_mono sub p)))

theorem extend (E : Finset ℕ) {L C : ℕ} (hL : 0 < L) (hC : L ≤ C)
    (X : Finset ℕ) (one : 1∈X) (valid : admissible C X) (good : ∀ x∈X, allowed E L x)
    (p a : ℕ) (N : ℕ) :
    ∃ Y : Finset ℕ, X ⊆ Y ∧ admissible C Y ∧ (∀ y∈Y, allowed E L y) ∧
      (p.Prime → C < p → a.Coprime p → settled Y p a) ∧
      Y.card ≤ X.card+1 ∧ ∀ y∈Y, y∉X → N < y := by
  classical
  by_cases needed : p.Prime ∧ C < p ∧ a.Coprime p ∧ ¬settled X p a
  swap
  · exact ⟨X,Subset.rfl,valid,good,fun pp hp ha => by_contra (fun h => needed ⟨pp,hp,ha,h⟩),
      by omega,fun y hy notMem => False.elim (notMem hy)⟩
  obtain ⟨pp,hp,ha,openSlot⟩ := needed
  let F := (2*(X.card+1)).primesLE
  obtain ⟨q,large,prime,target,classOne,others⟩ := choose_prime pp hL
    (Nat.not_dvd_of_pos_of_lt hL (hC.trans_lt hp)) F
    (fun _ hs => Nat.prime_of_mem_primesLE hs) a ha N
  let Y := insert (q^2) X
  have inc : X ⊆ Y := subset_insert _ _
  have showCell (s : ℕ) : cells Y s=insert ((q:ZMod s)^2) (cells X s) := by
    simp [Y,cells]
  have hit : (a:ZMod p)^2 ∈ cells Y p := by
    rw [showCell, (ZMod.natCast_eq_natCast_iff ..).mpr target]
    exact mem_insert_self _ _
  refine ⟨Y,inc,?_,?_,fun _ _ _ => Or.inl hit,card_insert_le ..,?_⟩
  · intro s ps hs
    by_cases eq : s=p
    · subst s
      have room : (cells X p).card < (p+1)/2 := lt_of_not_ge (fun h => openSlot (Or.inr h))
      rw [showCell]
      exact (card_insert_le ..).trans room
    by_cases small : s ≤ 2*(X.card+1)
    · have cls := others s (Nat.mem_primesLE.mpr ⟨small,ps⟩) eq
      have hq : (q:ZMod s)=1 := by simpa using (ZMod.natCast_eq_natCast_iff ..).mpr cls
      have oneCell : (1:ZMod s) ∈ cells X s := by simpa [cells] using
        (mem_image_of_mem (fun x : ℕ => (x:ZMod s)) one)
      simpa [showCell,hq,oneCell] using valid s ps hs
    · have count : (cells Y s).card ≤ X.card+1 := (card_image_le).trans (card_insert_le ..)
      omega
  · intro y hy
    rcases mem_insert.mp hy with rfl|old
    · exact Or.inr (Or.inr ⟨q,prime,classOne,rfl⟩)
    · exact good y old
  · intro y hy newPoint
    have eq := (mem_insert.mp hy).resolve_right newPoint
    rw [eq]
    exact large.trans_le (by nlinarith [prime.two_le] : q ≤ q^2)

end Green47SquareCoreExtension

#print axioms Green47SquareCoreExtension.cells
#print axioms Green47SquareCoreExtension.admissible
#print axioms Green47SquareCoreExtension.settled
#print axioms Green47SquareCoreExtension.allowed
#print axioms Green47SquareCoreExtension.cells_mono
#print axioms Green47SquareCoreExtension.settled_mono
#print axioms Green47SquareCoreExtension.extend
