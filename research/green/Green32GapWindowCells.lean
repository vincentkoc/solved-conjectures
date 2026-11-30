import Green32ModularShortLines
import Green32SpacedLinePacking

/-! # A cell bound for intersections of modular arithmetic progressions -/

namespace Green32GapWindowCells

open Finset Green32ModularShortLines

def box (a b : ℤ) (s : ℕ) (u : Point) : Prop :=
  (a ≤ u.1 ∧ u.1 ≤ a+s) ∧ (b ≤ u.2 ∧ u.2 ≤ b+s)

theorem diameter {a b : ℤ} {s : ℕ} {u v : Point} (hu : box a b s u) (hv : box a b s v) :
    |v.1-u.1| ≤ s ∧ |v.2-u.2| ≤ s := by
  rcases hu with ⟨⟨_,_⟩,⟨_,_⟩⟩
  rcases hv with ⟨⟨_,_⟩,⟨_,_⟩⟩
  exact ⟨abs_le.mpr ⟨by omega,by omega⟩,abs_le.mpr ⟨by omega,by omega⟩⟩

theorem aligned {p s : ℕ} {r t : ZMod p} {a b : ℤ} (S : Finset Point)
    (inside : ∀ u ∈ S, box a b s u) (on : ∀ u ∈ S, onLine p r t u)
    (small : 2*s^2 < p) {u v : Point} (hu : u∈S) (hv : v∈S) :
    ∀ x∈S,∀ y∈S,(v.1-u.1)*(y.2-x.2)=(v.2-u.2)*(y.1-x.1) := by
  have same {x} (hx : x∈S) : det u v x=0 := by
    have d := diameter (inside _ hu) (inside _ hv)
    have e := diameter (inside _ hu) (inside _ hx)
    exact in_box (on _ hu) (on _ hv) (on _ hx) d.1 d.2 e.1 e.2 small
  intro x hx y hy
  have e := same hx
  have f := same hy
  unfold det at e f
  linear_combination f-e

theorem capacity {p s D : ℕ} {r t : ZMod p} {a b : ℤ} (S : Finset Point)
    (inside : ∀ u ∈ S, box a b s u) (on : ∀ u ∈ S, onLine p r t u)
    (small : 2*s^2 < p)
    (apart : ∀ x∈S,∀ y∈S,x≠y → (D:ℤ) < |x.1-y.1| ∨ (D:ℤ) < |x.2-y.2|) :
    S.card ≤ s/(D+1)+1 := by
  by_cases tiny : S.card ≤ 1
  · exact tiny.trans (Nat.succ_le_succ (Nat.zero_le _))
  obtain ⟨u,hu,v,hv,ne⟩ := Finset.one_lt_card.mp (by omega : 1<S.card)
  have e := aligned S inside on small hu hv
  rcases le_total |v.2-u.2| |v.1-u.1| with horiz|vert
  · have nz : v.1-u.1 ≠ 0 := by
      intro z
      rw [z,abs_zero] at horiz
      have h := abs_nonpos_iff.mp horiz
      apply ne
      exact Prod.ext (by omega) (by omega)
    apply Green32SpacedLinePacking.bins S Prod.fst (a := a) (s := s) (D := D) (fun x hx => (inside x hx).1)
    intro x hx y hy xy
    exact (apart x hx y hy xy).elim id (fun q => q.trans_le (dominant nz horiz (e y hy x hx)))
  · have nz : v.2-u.2 ≠ 0 := by
      intro z
      rw [z,abs_zero] at vert
      have h := abs_nonpos_iff.mp vert
      apply ne
      exact Prod.ext (by omega) (by omega)
    apply Green32SpacedLinePacking.bins S Prod.snd (a := b) (s := s) (D := D) (fun x hx => (inside x hx).2)
    intro x hx y hy xy
    exact (apart x hx y hy xy).elim (fun q => q.trans_le (dominant nz vert (e y hy x hx).symm)) id

end Green32GapWindowCells

#print axioms Green32GapWindowCells.capacity
