import Green51ProjectedPopularTargets
import Green51RectangularPowerBounds

/-! # A single affine flat at a large ordered representation threshold -/

open scoped Pointwise

open Finset Green53BasisHoles Green51SparseFlatMatchings Green51TypicalGraphDoubles Green51RectangularGraphFlats Green51PopularGraphDimensions
namespace Green51PolynomialPopularFlats
open scoped Classical Pointwise
local notation "F" => ZMod 2

set_option maxHeartbeats 800000 in
theorem weighted_flat {n x m k h r g : ℕ} (E : Cube n ≃ₗ[F] Cube x×Cube m)
    (right : x≤ m+1) (thin : 8*k+12≤ m) (power : g+(m+1)≤ m/2*r) (rp : 0<r) (hp : 0<h)
    (room : 4*r^2*(g+4*2^k)≤h*(2^k-1)) {U : Finset (Cube n)}
    (target : U∈Green51SidonThinning.targets k univ) :
    (2:ℝ)^g*fraction (popular_hits E.toAddEquiv U h)≤2 := by
  classical
  by_cases yes : (popular_hits E.toAddEquiv U h).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp yes];simp [fraction]
  obtain ⟨f,hf⟩ := yes
  obtain ⟨H,inside,ub⟩ := projection_group E target
  obtain ⟨K,c,add,card⟩ := complementary_chart H
  let T := local_targets E.toAddEquiv H U
  let M : ℝ := Fintype.card K
  let P : ℝ := Fintype.card H
  let u : ℝ := T.card
  let t := g+4*2^k
  have sz := (Green51SidonThinning.target_inside target).1
  have upper : T.card≤2^k := (local_count E.toAddEquiv H U inside).trans_eq sz
  have down := vertical_loss E.toAddEquiv H U inside f ((mem_filter.mp hf).2.trans (popular_subset _ hp))
  change U.card≤T.card+1 at down
  have vroom : 4*r^2*t≤h*T.card := room.trans (Nat.mul_le_mul_left h (by omega))
  have q : Fintype.card (Cube m)=2^m := by simp [Cube,Fintype.card_pi]
  have sizes : Fintype.card K*Fintype.card H≤2*Fintype.card (Cube m) := by
    rw [card,q,Nat.mul_comm 2,←pow_succ];exact Nat.pow_le_pow_right (by decide) right
  have oc := heavy_tail (I:=↥K) T (h*T.card) r t rp (fun w hw => (mem_filter.mp hw).2.1) vroom sizes
  rw [q,Nat.cast_pow,Nat.cast_ofNat] at oc
  have hn : M≤(2:ℝ)^(m+1) := by
    have lo := Nat.le_mul_of_pos_right (Fintype.card K) (Fintype.card_pos (α:=↥H))
    dsimp [M];exact_mod_cast (lo.trans_eq card).trans (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) right)
  have pr : P≤(2:ℝ)^(k+1) := by dsimp [P];exact_mod_cast ub
  have ur : u≤(2:ℝ)^k := by dsimp [u];exact_mod_cast upper
  have p : 0≤P := Nat.cast_nonneg _
  have mpos : 0≤M := Nat.cast_nonneg _
  have v : 0≤u := Nat.cast_nonneg _
  have one := scale_first (m:=m) p v pr ur (h:=m/2) (by omega)
  have two := scale_second p v mpos pr ur hn (h:=m/2) (by omega)
  have busy := (block_terms p v mpos hn one two power).1
  have tail : (2:ℝ)^g*((2:ℝ)^(4*T.card)/2^t)≤1 := by
    rw [←mul_div_assoc,div_le_one (by positivity),←pow_add]
    apply exp_le
    dsimp [t];omega
  have raw := (weighted_probability E.toAddEquiv K H c add U h).trans oc
  have scaled := mul_le_mul_of_nonneg_left raw (show 0≤(2:ℝ)^g by positivity)
  change (2:ℝ)^g*fraction (popular_hits E.toAddEquiv U h)≤2
  change _≤(2:ℝ)^g*(M*(P*u/2^m)^r+(2:ℝ)^(4*T.card)/2^t) at scaled
  rw [mul_add] at scaled
  linarith only [scaled,busy,tail]

end Green51PolynomialPopularFlats

#print axioms Green51PolynomialPopularFlats.weighted_flat
