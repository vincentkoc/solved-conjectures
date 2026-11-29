import Green33ForcedCyclicTilingRows

/-! At the cycle-cover lower bound every occupied fiber has square-root
size. The classical cyclotomic coloring now applies to every forced row. -/
namespace Green33CyclicTileParity
open Finset Green33ForcedLift
open scoped Classical Pointwise
variable {I G H : Type*} [Fintype I] [AddCommGroup G] [AddCommGroup H]
  [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]

private theorem equal_sizes (u : I → ℕ) (σ : Equiv.Perm I) (s : ℕ)
    (edge : ∀ i,s^2≤u i*u (σ i)) (cap : ∑ i,u i ≤ Fintype.card I*s) : ∀ i,u i=s := by
  let f (i:I) : ℝ := u i
  have minimum (i:I) : 2*(s:ℝ) ≤ f i+f (σ i) := by
    have prod : (s:ℝ)^2≤f i*f (σ i) := by dsimp [f];exact_mod_cast edge i
    have pos : 0≤f i+f (σ i) := by dsimp [f];positivity
    by_contra! low
    have sq := mul_self_lt_mul_self pos low
    nlinarith only [sq,prod,sq_nonneg (f i-f (σ i))]
  have total : ∑ i,f i ≤ (Fintype.card I:ℝ)*s := by dsimp [f];exact_mod_cast cap
  have tight (i:I) : f i+f (σ i)=2*s := by
    by_contra neq
    have strict := lt_of_le_of_ne (minimum i) (Ne.symm neq)
    have cost := sum_lt_sum (s:=univ) (f:=fun _ : I => 2*(s:ℝ)) (g:=fun j=>f j+f (σ j))
      (fun j _=>minimum j) ⟨i,mem_univ _,strict⟩
    rw [sum_const,card_univ,nsmul_eq_mul,sum_add_distrib,Equiv.sum_comp σ f] at cost
    nlinarith only [cost,total]
  intro i
  have prod : (s:ℝ)^2≤f i*f (σ i) := by dsimp [f];exact_mod_cast edge i
  have eq : f (σ i)=2*(s:ℝ)-f i := by linarith only [tight i]
  rw [eq] at prod
  have value : f i=(s:ℝ) := by
    by_contra ne
    nlinarith only [prod,sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
  change (u i:ℝ)=(s:ℝ) at value
  exact_mod_cast value

theorem subset_bipartition {P : ℕ} [NeZero P] (large : 1<P)
    (π : G →+ H) (e : ZMod P ≃+ π.ker) (A : Finset G) (S : Finset H)
    (a : I → G) (σ : Equiv.Perm I)
    (cycle : ∀ i,forced S (π (a i)) (π (a (σ i))))
    (support : ∀ x∈A,π x∈S) (full : A+A=univ)
    (uniform : ∀ z,P ≤ (part π univ z).card) (s : ℕ) (square : P=s^2)
    (cap : (∑ i,(part π A (π (a i))).card) ≤ Fintype.card I*s) :
    ∃ color : I → Prop, ∀ i j, forced S (π (a i)) (π (a j)) → (color i ↔ ¬color j) := by
  let u i := (part π A (π (a i))).card
  have empty : missing A=∅ := by simp [missing,full]
  have bounds (i : I) : s^2≤u i*u (σ i) := by
    have step := (uniform _).trans (forced_row π A S support _ _ (cycle i))
    simpa only [square,empty,part,filter_empty,card_empty,zero_add,u] using step
  have count := equal_sizes u σ s bounds cap
  let p := P.minFac
  let _ : Fact p.Prime := ⟨Nat.minFac_prime (by omega)⟩
  refine ⟨fun i=>Polynomial.cyclotomic p ℤ ∣ tileMask (slice π e A (a i)),?_⟩
  intro i j pair
  have prod : u i*u j=P := by rw [count i,count j,square,pow_two]
  exact tile_color (Nat.minFac_dvd P) _ _ (exact_slices π e A S (a i) (a j) pair support full prod)

theorem forced_bipartition {P : ℕ} [NeZero P] (large : 1<P)
    (π : G →+ H) (e : ZMod P ≃+ π.ker) (A : Finset G) (S : Finset H)
    (a : I → G) (inj : Function.Injective (fun i=>π (a i))) (σ : Equiv.Perm I)
    (cycle : ∀ i,forced S (π (a i)) (π (a (σ i))))
    (support : ∀ x∈A,π x∈S) (full : A+A=univ)
    (uniform : ∀ z,P ≤ (part π univ z).card) (s : ℕ) (square : P=s^2)
    (cap : A.card ≤ Fintype.card I*s) :
    ∃ color : I → Prop, ∀ i j, forced S (π (a i)) (π (a j)) → (color i ↔ ¬color j) :=
  subset_bipartition large π e A S a σ cycle support full uniform s square ((part_subsum π A _ inj).trans cap)

#print axioms subset_bipartition
#print axioms forced_bipartition
end Green33CyclicTileParity
