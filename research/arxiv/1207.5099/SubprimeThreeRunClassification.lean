import SubprimeThreeRunPairShape
import SubprimeTwoRunTransfer

/-! Transfer a finite configuration classification back to every original starting state. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».ThreeRun

open TwoRun

def Covered (a b c : ℕ) : Prop :=
  SoundShape a b c ∨ SoundShape b c a ∨ SoundShape c a b

theorem known_iff (L : ℕ) (P : ℕ × ℕ) :
    known L P = true ↔
      (L=10 ∧ ∃ k < 10, (step^[k]) (127,509) = P) ∨
      (L=11 ∧ ∃ k < 11, (step^[k]) (37,199) = P) := by
  by_cases h : L=10
  · subst L
    simp [known,origin]
  by_cases h' : L=11
  · subst L
    simp [known,origin]
  simp [known,h,h']

theorem origin_period {L : ℕ} (h : L=10 ∨ L=11) : Function.IsPeriodicPt step L (origin L) := by
  rcases h with rfl | rfl <;> decide +kernel

theorem rotate_back {P : ℕ × ℕ} {L : ℕ} (hL : 0 < L) (hr : Function.IsPeriodicPt step L P)
    {i : ℕ} (hi : i < L) (h : known L (atState P i) = true) : known L P = true := by
  obtain ⟨hl,inside⟩ := Bool.and_eq_true_iff.mp h
  have hl' : L=10 ∨ L=11 := by simpa using hl
  obtain ⟨j,_,hj⟩ := List.any_eq_true.mp inside
  have eq := of_decide_eq_true hj
  let n := (L-i)+j
  have hret : (step^[n]) (origin L)=P := by
    rw [show n=(L-i)+j from rfl,Function.iterate_add_apply,eq]
    change (step^[L-i]) ((step^[i]) P)=P
    rw [← Function.iterate_add_apply,show L-i+i=L by omega,hr.eq]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨hl,List.any_eq_true.mpr ⟨n%L,List.mem_range.mpr (Nat.mod_lt _ hL),?_⟩⟩
  apply decide_eq_true
  rwa [(origin_period hl').iterate_mod_apply]

theorem classification_of_cover {N : ℕ} (cover : ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
    a+b+c+6 ≤ N → Covered a b c) {P : ℕ × ℕ} {L : ℕ} (hp : PositiveState P)
    (hL : 0 < L) (hi : L ≤ N) (hr : Function.IsPeriodicPt step L P)
    (nf : ¬ Function.IsFixedPt step P) (even : (evenPlaces P L).card = 3) :
    known L P = true := by
  have hn : P.1 ≠ P.2 := fun e => nf (equal_period_fixed P hp hL hr e)
  obtain ⟨i,j,k,hij,hjk,hk,A,B,C⟩ := three_cuts hp hn hL hr even
  obtain ⟨a,p,q,da,ha⟩ := A
  obtain ⟨b,r,s,db,hb⟩ := B
  obtain ⟨c,u,v,dc,hc⟩ := C
  have len : L=a+b+c+6 := by omega
  have cop (t : ℕ) (ht : t < L) : (atState P t).1.Coprime (atState P t).2 := by
    change pairGcd (atState P t)=1
    rw [gcd_period P hr ht.le]
    exact periodic_coprime P hp hn hL hr
  rcases cover a b c ha.length_pos hb.length_pos hc.length_pos (by omega) with h | h | h
  · apply rotate_back hL hr (i:=i) (by omega)
    rw [len]
    exact h ha hb hc (cop i (by omega))
  · apply rotate_back hL hr (i:=j) (by omega)
    rw [show L=b+c+a+6 by omega]
    exact h hb hc ha (cop j (by omega))
  · apply rotate_back hL hr (i:=k) hk
    rw [show L=c+a+b+6 by omega]
    exact h hc ha hb (cop k hk)

end Arxiv.«1207.5099».ThreeRun

#print axioms Arxiv.«1207.5099».ThreeRun.classification_of_cover
