import SubprimeCyclePrimitiveHeight

/-! Effective enumeration of every nonfixed positive state returning after a given length. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».CycleHeight

open TwoRun

private theorem fixed_diagonal {s : ℕ × ℕ} (hs : PositiveState s) {L : ℕ} (hL : 0<L)
    (ret : (step^[L]) s = s) (diag : s.1=s.2) : step s=s := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  have ⟨hx,hy⟩ := iterate_positive s hs n
  have low := subprime_two_le _ (show 2 ≤ ((step^[n]) s).1+((step^[n]) s).2 by omega)
  rw [Function.iterate_succ_apply'] at ret
  have l : 2 ≤ s.2 := (congrArg Prod.snd ret) ▸ low
  have sum : s.1+s.2=2*s.2 := by omega
  have hp : ¬ (2*s.2).Prime := Nat.not_prime_mul (by decide) (by omega)
  have hm : (2*s.2).minFac = 2 := (Nat.minFac_eq_two_iff _).mpr (dvd_mul_right ..)
  apply Prod.ext
  · exact diag.symm
  · change subprimePart (s.1+s.2)=s.2
    simp [sum,subprimePart,show ¬2*s.2<2 by omega,hp,hm]

theorem original_height {x y L : ℕ} (hx : 0<x) (hy : 0<y) (hL : 0<L)
    (ret : (step^[L]) (x,y)=(x,y)) (nonfixed : step (x,y)≠(x,y)) :
    max x y ≤ periodHeight L := by
  have hs : PositiveState (x,y) := ⟨hx,hy⟩
  have hl : 2 ≤ L := by
    by_contra! h
    have e : L=1 := by omega
    exact nonfixed (by simpa [e] using ret)
  have hne : (x,y).1 ≠ (x,y).2 := fun eq => nonfixed (fixed_diagonal hs hL ret eq)
  obtain ⟨a,b⟩ := period_height hs hne hl ret
  exact max_le a b

/-- All ordered positive, nonfixed states returning after exactly this many steps.
The return length need not be minimal. -/
def returningStates (L : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 (periodHeight L)) ×ˢ (Finset.Icc 1 (periodHeight L))).filter
    (fun s => step s ≠ s ∧ (step^[L]) s=s)

theorem mem_returningStates {s : ℕ × ℕ} {L : ℕ} (hL : 0<L) :
    s ∈ returningStates L ↔ 0<s.1 ∧ 0<s.2 ∧ step s≠s ∧ (step^[L]) s=s := by
  obtain ⟨x,y⟩ := s
  simp only [returningStates,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨hx,_⟩,⟨hy,_⟩⟩,hn,hr⟩
    exact ⟨hx,hy,hn,hr⟩
  · rintro ⟨hx,hy,hn,hr⟩
    have ⟨a,b⟩ := max_le_iff.mp (original_height hx hy hL hr hn)
    exact ⟨⟨⟨hx,a⟩,⟨hy,b⟩⟩,hn,hr⟩

#print axioms Arxiv.«1207.5099».CycleHeight.original_height
#print axioms Arxiv.«1207.5099».CycleHeight.mem_returningStates

end Arxiv.«1207.5099».CycleHeight
