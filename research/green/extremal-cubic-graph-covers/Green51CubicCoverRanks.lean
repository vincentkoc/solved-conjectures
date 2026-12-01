import Green51CubicActiveFibres

/-! # The possible numbers of lower-degree companions at the covering threshold -/

open scoped Pointwise

open Finset Green51FibreGraphs Green51CubicOmissions
open scoped Classical

namespace Green51CubicRigidity

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]
variable {I J : Type*} [Fintype I] [Fintype J]

def mixed_cover (u b a z : I → K) (d e : J → K) := ∀ h : K,h≠0 → ∀ v : K,
  (∃ i x,cubic (u i) (b i) (a i) (z i) x+cubic (u i) (b i) (a i) (z i) (x+h)=v) ∨
  ∃ j,d j*h^2+e j*h=v

theorem companion_phase (u b a z : I → K) (d e : J → K) (non : ∀ i,u i≠0)
    (odd : Algebra.trace F K 1=1) (cover : mixed_cover u b a z d e) (s t : K)
    (ns : s≠0) (active : phases u b a (s,t)=0) : ∃ j,t=d j*s+e j*s^2 := by
  let h := s⁻¹
  have nh : h≠0 := inv_ne_zero ns
  rcases cover h nh (t*h^3) with ⟨i,x,rep⟩ | ⟨j,eq⟩
  · have one := (trace_hit_iff (u i) (b i) (a i) (z i) h (t*h^3) (non i) nh odd).mp ⟨x,rep⟩
    have zero := congrFun active i
    change Algebra.trace F K ((t+b i*s+a i*s^2)/u i)=0 at zero
    have one' : Algebra.trace F K ((t+b i*s+a i*s^2)/u i)=1 := by simpa [h,ns] using one
    exact (zero_ne_one (zero.symm.trans one')).elim
  · refine ⟨j,?_⟩
    dsimp [h] at eq
    field_simp [ns] at eq
    linear_combination -eq

theorem fibre_budget (u b a z : I → K) (d e : J → K) (non : ∀ i,u i≠0)
    (odd : Algebra.trace F K 1=1) (cover : mixed_cover u b a z d e) (s t : K)
    (ns : s≠0) (active : phases u b a (s,t)=0) :
    2^(Module.finrank F (vertical (phases u b a)).ker) ≤ Fintype.card J := by
  classical
  rw [←fibre_size (phases u b a) s t active]
  let B := univ.image (fun j => d j*s+e j*s^2)
  have sub : univ.filter (fun v : K => phases u b a (s,v)=0) ⊆ B := by
    intro v hv
    obtain ⟨j,eq⟩ := companion_phase u b a z d e non odd cover s v ns (mem_filter.mp hv).2
    exact mem_image.mpr ⟨j,mem_univ _,eq.symm⟩
  apply le_trans _ (show B.card ≤ Fintype.card J from card_image_le.trans (by simp))
  apply card_le_card
  intro v hv
  apply sub
  simpa only [mem_filter,mem_univ,true_and] using hv

private theorem faster (n : ℕ) : 3+n < 2^(2+n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    calc 3+(n+1) ≤ 2^(2+n) := by omega
         _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)

theorem possible_slots {m p d l : ℕ} (budget : p+l ≤ m+1) (rank : d ≤ p)
    (pay : 2^(m-d) ≤ l) : (l=1 ∧ d=m ∧ p=m) ∨ (l=2 ∧ d=m-1 ∧ p=m-1) := by
  have nz : 0 < l := lt_of_lt_of_le (by positivity) pay
  have small : l ≤ 2 := by
    by_contra! big
    have grow := faster (l-3)
    have up : 2^(2+(l-3)) ≤ 2^(m-d) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  rcases (show l=1 ∨ l=2 by omega) with h|h
  · left
    by_contra! no
    have gap : 1 ≤ m-d := by omega
    have bound := Nat.pow_le_pow_right (show 0 < 2 by decide) gap
    norm_num at bound
    omega
  · right
    by_contra! no
    have gap : 2 ≤ m-d := by omega
    have bound := Nat.pow_le_pow_right (show 0 < 2 by decide) gap
    norm_num at bound
    omega

end Green51CubicRigidity

#print axioms Green51CubicRigidity.companion_phase
#print axioms Green51CubicRigidity.fibre_budget
#print axioms Green51CubicRigidity.possible_slots
