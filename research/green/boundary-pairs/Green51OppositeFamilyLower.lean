import Green51PairedExceptionCounts
import Green51BinomialSizeLaw

/-! # Asymptotic lower count for sumsets containing no hyperplane -/

open scoped Pointwise

namespace Green51BoundaryPairs
open Finset Filter Green51HyperplaneRoots Green51HyperplaneAsymptotic Green51HyperplaneForms Green51ProfileLaws
open scoped Classical Pointwise Topology
noncomputable def gapBudget (q : ℕ) : ℝ := 2*error q+(4*(q:ℝ)+1)*(16/81:ℝ)^q

theorem budget_limit : Tendsto gapBudget atTop (𝓝 0) := by
  have a := tendsto_pow_const_mul_const_pow_of_lt_one 1 (by norm_num : (0:ℝ)≤16/81) (by norm_num : (16:ℝ)/81<1)
  have b := tendsto_pow_const_mul_const_pow_of_lt_one 0 (by norm_num : (0:ℝ)≤16/81) (by norm_num : (16:ℝ)/81<1)
  unfold gapBudget
  simpa [add_mul,mul_assoc] using (error_tends_to_zero.const_mul 2).add ((a.const_mul 4).add b)

theorem good_lower {V : Type*} [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V]
    (q : ℕ) (sz : Fintype.card V=8*q) :
    1-gapBudget q ≤ ((goodRows V).card:ℝ) / leading q := by
  have pos : 0<Fintype.card V := Fintype.card_pos
  let d := 8*q-1
  have dp : 0<d := by dsimp [d]; omega
  have lo := (totals q sz).2
  rw [pattern_card] at lo
  have hi := clean_mass q sz
  have joint : leading q ≤ (goodRows V).card + 2*(1+d.choose 2*7^(2*q)) + d*((4*q+1)*2^(4*q)) := by
    dsimp only [leading,d]
    omega
  have jointR : (d:ℝ)*3^(4*q) ≤ ((goodRows V).card:ℝ)+2*(1+(d.choose 2:ℝ)*7^(2*q))+
      (d:ℝ)*(4*(q:ℝ)+1)*2^(4*q) := by
    rw [mul_assoc (d:ℝ)]
    exact_mod_cast joint
  have dpR : 0<(d:ℝ) := by exact_mod_cast dp
  have den : 0<(d:ℝ)*3^(4*q) := by positivity
  have tail : (16/81:ℝ)^q * 3^(4*q) = 2^(4*q) := by
    rw [div_pow,pow_mul,pow_mul]
    norm_num1
    field_simp
  change 1-(2*((1+(d.choose 2:ℝ)*7^(2*q))/((d:ℝ)*3^(4*q)))+
    (4*(q:ℝ)+1)*(16/81:ℝ)^q) ≤ ((goodRows V).card:ℝ) / ((leading q:ℕ):ℝ)
  rw [leading,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,le_div_iff₀ den]
  have cancel : ((1+(d.choose 2:ℝ)*7^(2*q))/((d:ℝ)*3^(4*q))) * ((d:ℝ)*3^(4*q)) =
      1+(d.choose 2:ℝ)*7^(2*q) := div_mul_cancel₀ _ den.ne'
  dsimp only [d] at cancel ⊢
  nlinarith only [cancel,jointR,congrArg (fun w:ℝ => ((d:ℝ)*(4*(q:ℝ)+1))*w) tail]

theorem outside_lower (η : ℝ) (bound : η<1) : ∀ᶠ n : ℕ in atTop,
    η * (16*scale n-1:ℕ) * (leading (scale n) : ℝ) < (outside (F × Half n)).card := by
  have grow : Tendsto scale atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1<(2:ℕ))
  filter_upwards [(budget_limit.comp grow).eventually_lt_const (by linarith : 0<1-η)] with n small
  let q := scale n
  have sz := half_size n
  have positive : 0<q := by dsimp [q,scale]; positivity
  have dpos : 0<8*q-1 := by omega
  have mult : (0:ℝ)<((16*q-1:ℕ):ℝ) := by exact_mod_cast (by omega : 0<16*q-1)
  have lead : (0:ℝ)<(leading q:ℝ) := by
    unfold leading
    exact_mod_cast Nat.mul_pos dpos (by positivity : 0<3^(4*q))
  have good := good_lower q sz
  have ratio : η < ((goodRows (Half n)).card:ℝ) / leading q := by
    change gapBudget q<1-η at small
    linarith
  have row := (lt_div_iff₀ lead).1 ratio
  have global := measured_pairs (V:=Half n)
  have fac : 2*Fintype.card (Half n)-1=16*q-1 := by rw [sz]; dsimp [q]; omega
  rw [fac] at global
  calc
    _ = ((16*q-1:ℕ):ℝ)*(η*(leading q:ℝ)) := by ring
    _ < ((16*q-1:ℕ):ℝ)*(goodRows (Half n)).card := mul_lt_mul_of_pos_left row mult
    _ ≤ _ := by exact_mod_cast global

end Green51BoundaryPairs

#print axioms Green51BoundaryPairs.gapBudget
#print axioms Green51BoundaryPairs.budget_limit
#print axioms Green51BoundaryPairs.good_lower
#print axioms Green51BoundaryPairs.outside_lower
