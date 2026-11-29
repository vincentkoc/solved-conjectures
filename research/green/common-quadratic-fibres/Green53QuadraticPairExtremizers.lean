import Green53QuadraticPolarDegree

/-! # Products of four-variable blocks attaining the representation bound -/

open scoped Pointwise

open Finset Green53PolynomialColours
namespace Green53CommonShiftSpace

local notation "F" => ZMod 2
abbrev FourBits := Fin 4 → F
def block_value (x : FourBits) : F := x 0 * x 1 + x 2 * x 3
def block_step (j : Fin 4) : F := if j=0 then 1 else 0
def block_map (d : ℕ) (x : Fin d → FourBits) (i : Fin d) := block_value (x i)

theorem block_quadratic (d : ℕ) (i : Fin d) : Degree 2 (fun x => block_map d x i) := by
  intro a b x
  simp only [fwdDiff,block_map,block_value,Pi.add_apply,Pi.zero_apply,zero_add]
  ring

theorem block_count : (univ.filter (fun x : FourBits =>
    block_value x=1 ∧ block_value (x+block_step)=1)).card = 2 := by decide

theorem tensor_count (d : ℕ) :
    (univ.filter (fun x : Fin d → FourBits => block_map d x=(fun _ => 1) ∧
      block_map d (x + fun _ => block_step)=(fun _ => 1))).card * 2^(3*d) =
      Fintype.card (Fin d → FourBits) := by
  let S := univ.filter (fun x : FourBits => block_value x=1 ∧ block_value (x+block_step)=1)
  have same : (univ.filter (fun x : Fin d → FourBits => block_map d x=(fun _ => 1) ∧
      block_map d (x + fun _ => block_step)=(fun _ => 1))) = Fintype.piFinset (fun _ : Fin d => S) := by
    ext x
    simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset,S]
    constructor
    · rintro ⟨h,k⟩ i
      exact ⟨congrFun h i,congrFun k i⟩
    · intro h
      exact ⟨funext (fun i => (h i).1),funext (fun i => (h i).2)⟩
  rw [same,Fintype.card_piFinset_const,show S.card=2 from block_count]
  simp only [Fintype.card_fun,Fintype.card_fin,ZMod.card]
  rw [← pow_add,← pow_mul]
  congr 1
  omega

end Green53CommonShiftSpace

#print axioms Green53CommonShiftSpace.block_value
#print axioms Green53CommonShiftSpace.block_step
#print axioms Green53CommonShiftSpace.block_map
#print axioms Green53CommonShiftSpace.block_quadratic
#print axioms Green53CommonShiftSpace.block_count
#print axioms Green53CommonShiftSpace.tensor_count
