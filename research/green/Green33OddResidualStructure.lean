import Green33OddResidualConcentration
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! An even-index subgroup is necessary for a nontrivial residual near the one-label boundary. -/
namespace Green33OddResidual
open Finset Green33AsymmetricGap Green33Multiplicity Green33TranslateOverlap Green33ReflectionRigidity
open scoped Pointwise

private theorem even_index {G : Type*} [AddCommGroup G] [Fintype G] (H : AddSubgroup G)
    (z:G) (twice : z+z∈H) (no:z∉H) : Even H.index := by
  classical
  by_contra odd
  have ho : Odd (Fintype.card (G ⧸ H)) := by
    rw [←Nat.card_eq_fintype_card,←H.index_eq_card]
    exact Nat.not_even_iff_odd.mp odd
  let x : G ⧸ H := z
  have zero : x+x=0 := (QuotientAddGroup.eq_zero_iff (z+z)).mpr twice
  have inside : x+x∈(⊥:AddSubgroup (G ⧸ H)) := by simpa only [AddSubgroup.mem_bot] using zero
  have e : x=0 := (AddSubgroup.mem_bot.mp (odd_half _ ho _ inside))
  exact no ((QuotientAddGroup.eq_zero_iff z).mp e)

open scoped Classical

/-- If every reflection misses at least two labels, the residual is nearly
contained in a coset of an even-index subgroup of order comparable to √k. -/
theorem subgroup_obstruction {q : ℕ+} (A : Finset (ZMod q)) (full : A+A=univ)
    (large : (10:ℝ)^216≤A.card) (upper : gap A≤(2+margin)*A.card)
    (no : ∀ c,2≤unpaired A c) :
    ∃ (c b : ZMod q) (H : AddSubgroup (ZMod q)),
      let U := A\reflectedPart A c
      Even H.index ∧ b∈good U (target A c) ∧ b+b-c∉H ∧
      15*U.card≤16*(good U (target A c)).card ∧
      (∀ z∈good U (target A c),z-b∈H) ∧
      256*(∑ z∈U,misses U (target A c) z)≤U.card^2 ∧
      16*(target A c).card≤17*U.card ∧
      0.999998*Real.sqrt A.card≤U.card ∧ (U.card:ℝ)≤1.00001*Real.sqrt A.card ∧
      0.9*Real.sqrt A.card≤Nat.card H ∧ (Nat.card H:ℝ)≤1.25*Real.sqrt A.card := by
  classical
  let k := (A.card:ℝ)
  have kp : 0<k := by change (10:ℝ)^216≤k at large;linarith
  let x := k^((1:ℝ)/12)
  have xn : 0≤x := Real.rpow_nonneg kp.le _
  have size : x^12=k := by dsimp only [x];rw [←Real.rpow_mul_natCast kp.le];norm_num
  have huge : 10^18≤x := by
    by_contra! h
    have z := pow_lt_pow_left₀ h xn (by decide : (12:ℕ)≠0)
    rw [size] at z
    change 10^216≤k at large
    norm_num at z large;linarith only [z,large]
  have xo : 1≤x := by linarith
  have root : x^6=Real.sqrt k := by
    apply (Real.sqrt_eq_iff_eq_sq kp.le (by positivity)).mpr (by nlinarith only [size]) |>.symm
  have asym (c:ZMod q) : reflectedPart A c≠A := by
    intro eq
    have z := no c
    simp [unpaired,eq] at z
  obtain ⟨c,basis⟩ := finite_certificate A full asym
  let C := reflectedPart A c
  let U := A\C
  let Y := target A c
  let B := good U Y
  let L := ⌈x⌉₊+3
  have lc : (L:ℝ)≥x+3 := by dsimp only [L];push_cast;linarith [Nat.le_ceil x]
  have hc : (L:ℝ)<x+4 := by dsimp only [L];push_cast;linarith [Nat.ceil_lt_add_one xn]
  have qbig : k≤(q:ℝ) := by dsimp only [k];exact_mod_cast (card_le_univ A).trans_eq (ZMod.card q)
  have short : L<q.val := by
    have z : x^3≤x^12 := pow_le_pow_right₀ xo (by decide)
    have cube : x+4≤x^3 := by
      nlinarith only [huge,mul_nonneg (show 0≤x-2 by linarith) (sq_nonneg x),sq_nonneg (x-1)]
    exact_mod_cast (show (L:ℝ)<(q:ℝ) by linarith)
  obtain ⟨h,D,V,P,a⟩ := finite_data A full c (L:=L) (by dsimp [L];omega) short
  have two : (2:ℝ)≤U.card := by change (2:ℝ)≤unpaired A c;exact_mod_cast no c
  obtain ⟨low,joint,tail⟩ := clean_bounds basis a two upper huge size (by linarith) (by linarith)
  have sq : (x^6)^2=k := by nlinarith only [size]
  have sp : 2048≤x^6 := by linarith [le_self_pow₀ xo (by decide : 6≠0)]
  obtain ⟨ul,uh,few,tight⟩ := concentration a sp sq (by linarith) low joint tail
  change 256*(∑ b∈U,(misses U Y b:ℝ))≤(U.card:ℝ)^2 at few
  change 16*(Y.card:ℝ)≤17*U.card at tight
  have fn : 256*(∑ b∈U,misses U Y b)≤U.card^2 := by exact_mod_cast few
  have tn : 16*Y.card≤17*U.card := by exact_mod_cast tight
  have ne : U.Nonempty := card_pos.mp (by change 0<unpaired A c;have := no c;omega)
  obtain ⟨H,carrier,b,bb,twice,absent⟩ := quotient_witness U Y c ne (fun _ hx => core_unpaired A c hx)
    (target_stable A c) tn fn
  change (H:Set (ZMod q))=((B-B:Finset (ZMod q)):Set (ZMod q)) at carrier
  have inH {z:ZMod q} : z∈H ↔ z∈B-B := by change z∈(H:Set _) ↔ _;rw [carrier];rfl
  have order : Nat.card H=(B-B).card := by
    calc
      Nat.card H = Nat.card ↥(B-B) := Nat.card_congr (Equiv.setCongr carrier)
      _ = _ := by simp
  have num := good_size U Y ne fn
  change 15*U.card≤16*B.card at num
  have upperH := good_difference_size U Y ne tn
  change 13*(B-B).card≤16*U.card at upperH
  have lb : B.card≤(B-B).card := by
    apply card_le_card_of_injOn (fun z=>z-b) (fun z hz=>sub_mem_sub hz bb) sub_left_injective.injOn
  rw [root] at ul uh
  change 0.999998*Real.sqrt k≤(U.card:ℝ) at ul
  change (U.card:ℝ)≤1.00001*Real.sqrt k at uh
  have lr : 15*(U.card:ℝ)≤16*B.card := by exact_mod_cast num
  have sr : (B.card:ℝ)≤(B-B).card := by exact_mod_cast lb
  have hr : 13*((B-B).card:ℝ)≤16*U.card := by exact_mod_cast upperH
  refine ⟨c,b,H,even_index H _ twice absent,bb,absent,num,fun _ hz => inH.mpr (sub_mem_sub hz bb),fn,tn,ul,uh,?_,?_⟩
  · rw [order];change 0.9*Real.sqrt k≤_;linarith [Real.sqrt_nonneg k]
  · rw [order];change _≤1.25*Real.sqrt k;linarith [Real.sqrt_nonneg k]

#print axioms subgroup_obstruction
end Green33OddResidual
