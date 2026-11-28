import Erdos722SmallerFlatGap

/-! # Blocks that distinguish two binary affine hyperplanes -/
namespace Erdos722.BinaryFlats
open Finset QuadCompletion QuadSwitch FourPoint
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec

theorem closed_inter {d : ℕ} {C D : Finset (Cube d)} (hc : Closed C) (hd : Closed D) : Closed (C∩D) := by
  intro x hx y hy z hz
  simp only [mem_inter] at hx hy hz ⊢
  exact ⟨hc _ hx.1 _ hy.1 _ hz.1,hd _ hx.2 _ hy.2 _ hz.2⟩

/-- Every proper affine subflat occupies at most half its ambient flat. -/
theorem double_card_le_of_proper {d : ℕ} {C D : Finset (Cube d)} (hc : Closed C) (hd : Closed D)
    (sub : C⊂ D) : 2*C.card≤D.card := by
  by_cases ne : C.Nonempty
  · obtain ⟨x,hx,out⟩ := exists_of_ssubset sub
    have le := card_le_card (extend_subset sub.subset hd hx)
    rwa [extend_card ne hc out] at le
  · simp [not_nonempty_iff_eq_empty.mp ne]

private theorem quad_growth (q : ℕ) : 4*fourInside (2^q)≤fourInside (2^(q+1)) := by
  cases q with
  | zero => decide
  | succ q =>
    let m := 2^(q+1)
    have hm : 2≤m := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤q+1)
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hm
    have T := triple_block_number (q+1+1)
    have H := triple_block_number (q+1)
    have eq : 2^(q+1+1)=2*m := by dsimp [m];ring
    change 24*fourInside (2^(q+1+1))=2^(q+1+1)*(2^(q+1+1)-1)*(2^(q+1+1)-2) at T
    change 24*fourInside m=m*(m-1)*(m-2) at H
    rw [eq] at T ⊢
    change m=2+j at hj
    change 4*fourInside m≤fourInside (2*m)
    have a : m-1=1+j := by omega
    have b : m-2=j := by omega
    have c : 2*m-1=3+2*j := by omega
    have e : 2*m-2=2+2*j := by omega
    rw [a,b,hj] at H
    rw [c,e,hj] at T
    rw [hj]
    nlinarith only [H,T,Nat.zero_le j,Nat.zero_le (j*j),Nat.zero_le (j*j*j)]

theorem mixed_blocks_many (q : ℕ) :
    blockNumber (2^(q+1))≤2*twoInside (2^(q+1)) (2^q) := by
  have total := (hyperplane_profile q).2.2
  have grow : 4*fourInside (2^q)≤blockNumber (2^(q+1)) := quad_growth q
  omega

theorem distinguishing_blocks_many {q : ℕ} (hq : 2≤q) {C D : Finset (Cube (q+1))}
    (hc : Closed C) (hd : Closed D) (sc : C.card=2^q) (sd : D.card=2^q) (ne : C≠D) :
    blockNumber (2^(q+1))/32≤fourInside C.card-fourInside (C∩D).card := by
  have proper : C∩D⊂ C := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left,?_⟩
    intro eq
    exact ne (eq_of_subset_of_card_le (eq ▸ inter_subset_right (s₁:=C) (s₂:=D)) (by omega))
  have half := double_card_le_of_proper (closed_inter hc hd) hc proper
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q≠0)
  have size : (C∩D).card≤2^r := by rw [sc,pow_succ] at half;omega
  have mono : fourInside (C∩D).card≤fourInside (2^r) := Nat.div_le_div_right (Nat.choose_le_choose 3 size)
  have grow := quad_growth r
  have total := hyperplane_blocks_lower hq
  rw [sc]
  simp only [Nat.succ_eq_add_one] at total ⊢
  omega

#print axioms closed_inter
#print axioms double_card_le_of_proper
#print axioms mixed_blocks_many
#print axioms distinguishing_blocks_many
end
end Erdos722.BinaryFlats
