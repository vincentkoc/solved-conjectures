import Erdos722SafeBlockCandidates

/-! One independent partial packing meeting all the specified target
intervals. The global cost of having too many marked blocks is paid once. -/
namespace Erdos722.UnavoidableOverlap
open Finset
open scoped Classical
noncomputable section
variable {X I : Type*} [DecidableEq X] [Fintype I]

theorem mass_of_cover (V : Finset X) {q : ℝ} (lo : 0≤q) (hi : q≤1)
    (A : Finset X → Prop) (B : I → Finset X → Prop)
    (cover : ∀ P⊆V,A P ∨ ∃ i,B i P) :
    1≤chance V q A+∑ i,chance V q (B i) := by
  let a (P : Finset X) : ℝ := if A P then 1 else 0
  let b (i : I) (P : Finset X) : ℝ := if B i P then 1 else 0
  have h (P : Finset X) (sub : P⊆V) : 1≤a P+∑ i,b i P := by
    have bn (i : I) : 0≤b i P := by dsimp [b];split <;> norm_num
    rcases cover P sub with ha|⟨i,ii⟩
    · simp [a,ha,sum_nonneg (fun j _ => bn j)]
    · have le := single_le_sum (s:=univ) (f:=fun j : I => b j P) (fun j _ => bn j) (mem_univ i)
      have eq : b i P=1 := if_pos ii
      have an : 0≤a P := by dsimp [a];split <;> norm_num
      linarith
  have avg := average_mono lo hi h
  rw [average_const] at avg
  apply avg.trans_eq
  change ∑ P∈V.powerset,weight q V P*(a P+∑ i,b i P) = _
  simp only [mul_add,mul_sum,sum_add_distrib]
  congr 1
  exact sum_comm

theorem oversize_tail (V : Finset X) {q δ : ℝ} {C D : ℕ} (lo : 0≤q) (hi : q≤1)
    (pos : 0<δ*D) (small : q*V.card*C≤δ*D/2) :
    chance V q (fun P => δ*D<(P.card:ℝ)*C)≤1/2 := by
  let a := (C:ℝ)/(δ*D)
  have le (P : Finset X) : (if δ*D<(P.card:ℝ)*C then (1:ℝ) else 0)≤a*P.card := by
    split_ifs with big
    · dsimp only [a]
      rw [div_mul_eq_mul_div,le_div_iff₀ pos,one_mul,mul_comm]
      simpa only [mul_comm] using big.le
    · dsimp only [a]
      positivity
  have h := average_mono (V:=V) lo hi (fun P _ => le P)
  rw [average_scale,expected_marks] at h
  apply h.trans
  dsimp only [a]
  rw [div_mul_eq_mul_div,div_le_iff₀ pos]
  linarith only [small]

theorem simultaneous_marking {R : X → X → Prop} (V : Finset X) (T : I → Finset X) {C D : ℕ}
    (sub : ∀ i,T i⊆V) (sz : ∀ i,(T i).card=D) (ind : ∀ i,compatible R (T i))
    (deg : ∀ i,∀ y∈V,((T i).filter fun x => R x y).card≤C)
    {q δ : ℝ} (lo : 0≤q) (hi : q≤1) (pd : 0<δ) (half : δ≤1/2) (dp : 0<D)
    (small : q*V.card*C≤δ*D/2)
    (room : 2*(Fintype.card I:ℝ)*Real.exp (-δ^2*(q*D))<1/2) :
    ∃ E⊆V,compatible R E ∧ ∀ i,(1-3*δ)*(q*D)<((E∩T i).card:ℝ) ∧
      ((E∩T i).card:ℝ)<(1+3*δ)*(q*D) := by
  let L := (1-3*δ)*(q*D)
  let H := (1+3*δ)*(q*D)
  let big (P : Finset X) := δ*D<(P.card:ℝ)*C
  let bad : I⊕I → Finset X → Prop
    | .inl i,P => (P.card:ℝ)*C≤δ*D ∧ ((isolated R P∩T i).card:ℝ)≤L
    | .inr i,P => H≤((isolated R P∩T i).card:ℝ)
  let z := Real.exp (-δ^2*(q*D))
  have cost (j : I⊕I) : chance V q (bad j)≤z := by
    rcases j with i|i
    · simpa only [sz i,bad,L,z] using fixed_lower_tail (sub i) (ind i) (deg i) lo hi pd.le half
    · simpa only [sz i,bad,H,z] using fixed_upper_tail (R:=R) (sub i) lo hi pd.le half
  by_contra! fail
  have cover (P : Finset X) (hP : P⊆V) : big P ∨ ∃ j,bad j P := by
    by_cases h : big P
    · exact Or.inl h
    · obtain ⟨i,miss⟩ := fail (isolated R P) ((filter_subset ..).trans hP) (isolated_compatible R P)
      by_cases low : ((isolated R P∩T i).card:ℝ)≤L
      · exact Or.inr ⟨.inl i,le_of_not_gt h,low⟩
      · exact Or.inr ⟨.inr i,miss (lt_of_not_ge low)⟩
  have h := mass_of_cover V lo hi big bad cover
  have ll := oversize_tail V lo hi (mul_pos pd (by exact_mod_cast dp)) small
  have ss := sum_le_sum (s:=(univ : Finset (I⊕I))) (fun j _ => cost j)
  simp only [sum_const,card_univ,Fintype.card_sum,Nat.cast_add,nsmul_eq_mul] at ss
  change chance V q big≤1/2 at ll
  change 2*(Fintype.card I:ℝ)*z<1/2 at room
  linarith

#print axioms mass_of_cover
#print axioms oversize_tail
#print axioms simultaneous_marking
end
end Erdos722.UnavoidableOverlap
