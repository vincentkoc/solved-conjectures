import Green33SevenFiberNonattainment

/-! Each disjoint forced triangle pays an integer excess at square cofactor.
The seventh fiber in the order-17 example is attached to both triangles. -/
namespace Green33CyclicTileParity
open Finset Green33ForcedLift Green33ForcedCycles Green33AllCofactorRepair
open scoped Pointwise

theorem triangle_gap {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H]
    [DecidableEq G] [DecidableEq H] {P : ℕ} [NeZero P] (large : 1<P) (π : G →+ H)
    (e : ZMod P ≃+ π.ker) (A : Finset G) (S : Finset H) (a b c : G)
    (ab : forced S (π a) (π b)) (bc : forced S (π b) (π c)) (ca : forced S (π c) (π a))
    (support : ∀ x∈A,π x∈S) (full : A+A=univ) (uniform : ∀ z,P≤(part π univ z).card)
    (s : ℕ) (square : P=s^2) :
    3*s+1≤(part π A (π a)).card+(part π A (π b)).card+(part π A (π c)).card := by
  classical
  by_contra! low
  let v : Fin 3 → G := ![a,b,c]
  let σ : Equiv.Perm (Fin 3) := Equiv.addRight 1
  have rows (i : Fin 3) : forced S (π (v i)) (π (v (σ i))) := by
    fin_cases i
    · exact ab
    · exact bc
    · exact ca
  have cost : (∑ i,(part π A (π (v i))).card)≤Fintype.card (Fin 3)*s := by
    rw [Fin.sum_univ_three,Fintype.card_fin]
    change (part π A (π a)).card+_+_≤3*s
    exact Nat.le_of_lt_succ low
  obtain ⟨col,h⟩ := subset_bipartition large π e A S v σ rows support full uniform s square cost
  have h0 := h 0 1 ab
  have h1 := h 1 2 bc
  have h2 := h 2 0 ca
  tauto

private theorem pair_sum {s x y : ℕ} (cap : s^2≤x*y) :
    2*s≤x+y ∧ (x<s → 2*s<x+y) := by
  have c : (s:ℝ)^2≤(x:ℝ)*y := by exact_mod_cast cap
  have lo : 2*(s:ℝ)≤(x:ℝ)+y := by
    by_contra! low
    have sq := mul_self_lt_mul_self (by positivity : 0≤(x:ℝ)+y) low
    nlinarith only [sq,c,sq_nonneg ((x:ℝ)-y)]
  refine ⟨by exact_mod_cast lo,?_⟩
  intro small
  have diff : (x:ℝ)≠s := by exact_mod_cast small.ne
  by_contra! upper
  have other : (x:ℝ)+y≤2*(s:ℝ) := by exact_mod_cast upper
  have eq : (y:ℝ)=2*(s:ℝ)-x := by linarith only [other,lo]
  rw [eq] at c
  nlinarith only [c,sq_pos_of_ne_zero (sub_ne_zero.mpr diff)]

private theorem forced_edges :
    let E := fun i j : Fin 7 => Green33CycleProfiles.Edge (sumRows (M:=17) sevenLabels) i j
    E 0 1 ∧ E 1 6 ∧ E 6 0 ∧ E 3 4 ∧ E 4 5 ∧ E 5 3 ∧ E 2 5 ∧ E 2 6 := by
  dsimp only
  unfold Green33CycleProfiles.Edge
  decide +kernel

/-- Two disjoint forced triangles give two extra labels at every nontrivial
square cofactor for the seven-site seed. -/
theorem seven_two_extra (P : ℕ+) (large : 1<P.val) (s : ℕ) (square : P.val=s^2)
    (B : Finset (ZMod ((17:ℕ+)*P))) (full : B+B=univ)
    (support : ∀ x∈B,reduction 17 P x∈sevenSeed) : 7*s+2≤B.card := by
  classical
  let π := reduction 17 P
  let a (i:Fin 7) : ZMod ((17:ℕ+)*P) := place (sevenLabels i) (0:ZMod P)
  let u (i:Fin 7) := (part π B (π (a i))).card
  have red (i:Fin 7) : π (a i)=sevenLabels i := reduction_place _ _
  have onto : ∀ x∈sevenSeed,∃ i,sevenLabels i=x := by decide +kernel
  have inj : Function.Injective sevenLabels := by
    change ∀ i j:Fin 7,sevenLabels i=sevenLabels j→i=j
    decide +kernel
  have inject : Function.Injective (fun i=>π (a i)) := by simpa only [red] using inj
  have sum : (∑ i,u i)≤B.card := part_subsum π B _ inject
  rw [show (∑ i,u i)=u 0+u 1+u 2+u 3+u 4+u 5+u 6 by simp [Fin.sum_univ_succ,add_assoc]] at sum
  obtain ⟨t01,t16,t60,t34,t45,t53,t25,t26⟩ := forced_edges
  let F := fun i j => forced sevenSeed (π (a i)) (π (a j))
  have edge {i j : Fin 7} (h : Green33CycleProfiles.Edge (sumRows (M:=17) sevenLabels) i j) : F i j := by
    change forced sevenSeed (π (a i)) (π (a j))
    simpa only [red] using edge_forces_pair sevenSeed sevenLabels onto h
  obtain ⟨e⟩ := reduction_kernel_chart 17 P
  have tri (i j k:Fin 7) (h1:F i j) (h2:F j k) (h3:F k i) : 3*s+1≤u i+u j+u k :=
    triangle_gap large π e B sevenSeed _ _ _ h1 h2 h3 support full (cyclic_fiber_lower 17 P) s square
  have left := tri 0 1 6 (edge t01) (edge t16) (edge t60)
  have right := tri 3 4 5 (edge t34) (edge t45) (edge t53)
  by_cases big : s≤u 2
  · omega
  have empty : missing B=∅ := by unfold missing;rw [full,sdiff_self];rfl
  have bound (i j:Fin 7) (h:F i j) : s^2≤u i*u j := by
    have step := (cyclic_fiber_lower 17 P _).trans (forced_row π B sevenSeed support _ _ h)
    simpa only [square,empty,part,filter_empty,card_empty,zero_add,u] using step
  have p01 := (pair_sum (bound 0 1 (edge t01))).1
  have p34 := (pair_sum (bound 3 4 (edge t34))).1
  have p25 := (pair_sum (bound 2 5 (edge t25))).2 (lt_of_not_ge big)
  have p26 := (pair_sum (bound 2 6 (edge t26))).2 (lt_of_not_ge big)
  omega

#print axioms triangle_gap
#print axioms seven_two_extra
end Green33CyclicTileParity
