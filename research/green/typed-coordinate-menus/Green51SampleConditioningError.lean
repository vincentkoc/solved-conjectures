import Green51OrderedCoverSamples
import Green51DistinctDrawFactors
import Mathlib.Tactic

/-! # A uniform event bound for passing from words to fixed-size subsets -/

open scoped Pointwise

open Finset Function Real Green51ExactTilingMenus
namespace Green51TypedCoordinateMenus
open scoped Classical Pointwise

theorem conditioned_error {G : Type*} [Fintype G] [DecidableEq G] {b : ℕ} (pop : 0<Fintype.card G)
    (room : b≤Fintype.card G) (S : Finset (Finset G)) (size : ∀ B∈S,B.card=b)
    (E : Finset (Fin b → G)) (agree : ∀ v,Injective v → (v∈E ↔ sample_image v∈S)) :
    |(S.card:ℝ)/((Fintype.card G).choose b:ℝ)-(E.card:ℝ)/(Fintype.card G:ℝ)^b|≤1-distinct_draw (Fintype.card G) b := by
  classical
  let I := univ.filter (fun v : Fin b → G => Injective v)
  have inter : E∩I=univ.filter (fun v : Fin b → G => sample_image v∈S) := by
    ext v
    simp only [mem_inter,I,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨hv,hi⟩;exact (agree v hi).mp hv
    · intro h;have hi := (image_card v).mp (size _ h);exact ⟨(agree v hi).mpr h,hi⟩
  have eqI : I=univ.filter (fun v : Fin b → G => sample_image v∈(univ : Finset G).powersetCard b) := by
    ext v;simp [I,image_card]
  have ifull : I.card=(Fintype.card G).choose b*b.factorial := by
    rw [eqI,ordered_event _ (fun _ mem => (mem_powersetCard.mp mem).2),card_powersetCard,card_univ]
  have num := ordered_event S size
  rw [←inter] at num
  have cover := card_union_add_card_inter E I
  have cap : (E∪I).card≤(Fintype.card G)^b := by simpa using card_le_univ (E∪I)
  have lower : S.card*b.factorial≤E.card := num ▸ card_le_card (inter_subset_left (s₁:=E) (s₂:=I))
  have upper : E.card+((Fintype.card G).choose b*b.factorial)≤(Fintype.card G)^b+S.card*b.factorial := by omega
  have sl : S.card≤(Fintype.card G).choose b := by
    simpa using card_le_card (show S⊆univ.powersetCard b from fun B h => mem_powersetCard.mpr ⟨subset_univ _,size B h⟩)
  let V := (Fintype.card G:ℝ)^b
  let C := ((Fintype.card G).choose b:ℝ)
  let F := (b.factorial:ℝ)
  let P := (S.card:ℝ)/C
  let D := distinct_draw (Fintype.card G) b
  let U := (E.card:ℝ)/V
  have vp : 0<V := pow_pos (by exact_mod_cast pop) _
  have cp : 0<C := by dsimp [C];exact_mod_cast Nat.choose_pos room
  have eq : D=C*F/V := by dsimp [D,C,F,V,distinct_draw];rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,mul_comm]
  have prod : D*P=(S.card:ℝ)*F/V := by rw [eq];dsimp [P];field_simp
  have pp : 0≤P := by dsimp [P];positivity
  have pu : P≤1 := (div_le_one cp).mpr (by dsimp [C];exact_mod_cast sl)
  have du : D≤1 := draw_upper pop _
  have left : D*P≤U := by rw [prod];exact div_le_div_of_nonneg_right (by dsimp [F];exact_mod_cast lower) vp.le
  have add : U+D≤1+D*P := by
    rw [prod,eq]
    change (E.card:ℝ)/V+C*F/V≤1+(S.card:ℝ)*F/V
    rw [←add_div]
    apply (div_le_iff₀ vp).mpr
    rw [add_mul,one_mul,div_mul_cancel₀ _ vp.ne']
    dsimp [C,F,V];exact_mod_cast upper
  change |P-U|≤1-D
  rw [abs_le]
  constructor <;> nlinarith only [left,add,mul_nonneg pp (sub_nonneg.mpr du),mul_nonneg (sub_nonneg.mpr pu) (sub_nonneg.mpr du)]

end Green51TypedCoordinateMenus

#print axioms Green51TypedCoordinateMenus.conditioned_error
