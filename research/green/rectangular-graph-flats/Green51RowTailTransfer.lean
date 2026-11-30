import Green51CosetFunctionSamples
import Green51RectangularPowerBounds
import Green51SparseCouponEntropy

/-! # An exponential bound for a prescribed affine target in a rectangular graph -/

open scoped Pointwise

open Finset Green53BasisHoles
namespace Green51RectangularGraphFlats
open scoped Classical Pointwise
local notation "F" => ZMod 2

theorem four_blocks {x k : ℕ} (H K : Submodule F (Cube x)) (card : Fintype.card K*Fintype.card H=2^x)
    (small : Fintype.card H≤2^(k+1)) (far : k+2<x) : ∃ j, Fintype.card K=j*4 := by
  let d := Module.finrank F K
  have eq : Fintype.card K=2^d := block_card_powers K
  have big : 2≤d := by
    by_contra! lo
    have two : 2^d≤2 := Nat.pow_le_pow_right (by decide : 0<2) (by omega : d≤1)
    have bound := Nat.mul_le_mul (eq.le.trans two) small
    rw [card,show 2*2^(k+1)=2^(k+2) by rw [pow_succ 2 (k+1),Nat.mul_comm]] at bound
    exact (Nat.not_le.mpr (Nat.pow_lt_pow_right (by decide : 1<2) far)) bound
  refine ⟨2^(d-2),?_⟩
  rw [eq,show 4=2^2 by decide,←pow_add]
  congr 1
  omega

set_option maxHeartbeats 700000 in
theorem single_flat {n x m : ℕ} (E : Cube n ≃ₗ[F] Cube x×Cube m) (large : 2^40≤n)
    (span : n≤2*m+1) (lower : m≤n) (left : m≤x) (right : x≤ m+1) {U : Finset (Cube n)}
    (target : U∈Green51SidonThinning.targets (block_dim n) univ) :
    (2:ℝ)^(n*(block_dim n+1)+m+3)*Green51TypicalGraphDoubles.fraction (hitting E.toAddEquiv U)≤3 := by
  classical
  let k := block_dim n
  let r := 8*(k+2)
  let P := 4*r^3+1
  let t := 2^k-P
  let h := m/2
  let g := n*(k+1)+m+3
  obtain ⟨small,one,two,exp,fill,entropy⟩ := row_parameters n m large span lower
  change 8*k+12≤ m at small
  change g+(m+1)≤h*r at exp
  change P+t=2^k at fill
  change 16*(g+k*P)≤t at entropy
  by_cases yes : (hitting E.toAddEquiv U).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp yes]
    simp [Green51TypicalGraphDoubles.fraction]
  obtain ⟨f,hf⟩ := yes
  obtain ⟨H,inside,ub⟩ := projection_group E target
  obtain ⟨K,c,add,card⟩ := complementary_chart H
  change Fintype.card H≤2^(k+1) at ub
  obtain ⟨j,four⟩ := four_blocks H K card ub (by omega)
  let T := local_targets E.toAddEquiv H U
  have sz : U.card=2^k := (Green51SidonThinning.target_inside target).1
  have upper : T.card≤2^k := (local_count E.toAddEquiv H U inside).trans_eq sz
  have down := vertical_loss E.toAddEquiv H U inside f (mem_filter.mp hf).2
  change U.card≤T.card+1 at down
  have pos : 0<P := by dsimp [P];omega
  have lowerT : t≤T.card := by omega
  have room : r*(4*r^2)+t≤T.card := by dsimp [P] at fill;nlinarith only [fill,down,sz]
  have q : Fintype.card (Cube m)=2^m := by simp [Cube,Fintype.card_pi]
  have sizes : Fintype.card K*Fintype.card H≤2*Fintype.card (Cube m) := by
    rw [card,q,Nat.mul_comm 2,←pow_succ]
    exact Nat.pow_le_pow_right (by decide) right
  have oc := occupancy_estimate (I:=↥K) T r t j (fun w hw => (mem_filter.mp hw).2.1) room four sizes
  rw [q,Nat.cast_pow,Nat.cast_ofNat] at oc
  let N : ℝ := Fintype.card K
  let S : ℝ := Fintype.card H
  let u : ℝ := T.card
  have np : 0≤N := Nat.cast_nonneg _
  have sp : 0≤S := Nat.cast_nonneg _
  have up : 0≤u := Nat.cast_nonneg _
  have cast_bound (i b : ℕ) (hi : i≤2^b) : (i:ℝ)≤(2:ℝ)^b := by exact_mod_cast hi
  have hn : N≤(2:ℝ)^(m+1) := by
    have s := Nat.le_mul_of_pos_right (Fintype.card K) (Fintype.card_pos (α:=↥H))
    exact cast_bound _ _ ((s.trans_eq card).trans (Nat.pow_le_pow_right (by decide : 0<2) right))
  have hS : S≤(2:ℝ)^(k+1) := cast_bound _ _ ub
  have hu : u≤(2:ℝ)^k := cast_bound _ _ upper
  have a := scale_first sp up hS hu one
  have b := scale_second sp up np hS hu hn two
  obtain ⟨rare,many⟩ := block_terms sp up np hn a b exp
  have marks := coupon_term fill lowerT upper entropy
  have raw := (restricted_probability E.toAddEquiv U K H c add).trans oc
  have bd := mul_le_mul_of_nonneg_left raw (show 0≤(2:ℝ)^g by positivity)
  change (2:ℝ)^g*Green51TypicalGraphDoubles.fraction (hitting E.toAddEquiv U)≤3
  change _≤(2:ℝ)^g*(N*(S*u/2^m)^r+(N*(S*u/2^m)^2)^r+(T.card.choose t:ℝ)*(15/16:ℝ)^t) at bd
  rw [mul_add,mul_add] at bd
  linarith only [bd,rare,many,marks]

end Green51RectangularGraphFlats

#print axioms Green51RectangularGraphFlats.four_blocks
#print axioms Green51RectangularGraphFlats.single_flat
