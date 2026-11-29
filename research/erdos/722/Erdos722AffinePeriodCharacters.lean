import Erdos722LocalEditPeriodRanks
import Erdos722ReplacedTransversalMotions

/-! # Single binary characters on affine fibre shifts -/
namespace Erdos722.EditSpectrum
open FourPoint LatinFillings PathTransport FourSymbolTranslations
noncomputable section

theorem symbol_xor (x y : Fibre) :
    symbolDirection (x+y)=symbolDirection x ^^^ symbolDirection y := by
  have cancel : ∀ a b c d : S, a ^^^ b=(a ^^^ c) ^^^ d → b=c ^^^ d := by decide +kernel
  apply cancel (symbols 0)
  have lift (z : Fibre) : symbols z=symbols 0 ^^^ symbolDirection z := by
    simpa only [zero_add] using symbols_add (0:Fibre) z
  rw [←lift,←lift,symbols_add]

def inputDirections (t : Assignment) : S×S×S :=
  (symbolDirection (t 0),symbolDirection (t 1),symbolDirection (t 2))

theorem input_add (t u : Assignment) : inputDirections (t+u)=combine (inputDirections t) (inputDirections u) := by
  simp only [inputDirections,Pi.add_apply,symbol_xor,combine]

def phaseHom (i : Fin 6) : Assignment →+ ZMod 2 where
  toFun t := phase i (inputDirections t)
  map_add' t u := by rw [input_add,phase_add]
  map_zero' := by
    have z : ∀ i : Fin 6, phase i (0,0,0)=0 := by decide +kernel
    simpa only [inputDirections,Pi.zero_apply,symbol_direction_zero] using z i

theorem common_iff_fixed (q : Quasigroup) (t : Assignment) (zero : ∑ j,t j=0) :
    Common q.val (inputDirections t) ↔ fixedBy t q := by
  have last : t 3=t 0+t 1+t 2 := by
    rw [Fin.sum_univ_four] at zero
    calc t 3=0+t 3 := (zero_add _).symm
         _=(t 0+t 1+t 2+t 3)+t 3 := by rw [zero]
         _=_ := by rw [add_assoc,fibre_double,add_zero]
  simp only [fibre_fixed_iff,fixed_table_iff,Common,inputDirections,last,symbol_xor]

theorem fixed_flag_step (i : Fin 6) (t : Assignment) (zero : ∑ j,t j=0) :
    fixedBy t (flagCube i.castSucc) ↔ fixedBy t (flagCube i.succ) ∧ phaseHom i t=0 := by
  rw [←common_iff_fixed _ _ zero,←common_iff_fixed _ _ zero]
  exact flag_step _ _

theorem fixed_flag_bottom (t : Assignment) (zero : ∑ j,t j=0) : fixedBy t (flagCube 0) ↔ t=0 := by
  rw [←common_iff_fixed _ _ zero,flag_bottom]
  constructor
  · intro eq
    have sx : ∀ z : Fibre, symbolDirection z=0 → z=0 :=
      fun z h => symbolDirection.injective (h.trans symbol_direction_zero.symm)
    have a := sx _ (congrArg Prod.fst eq)
    have b := sx _ (congrArg (fun u : S×S×S => u.2.1) eq)
    have c := sx _ (congrArg (fun u : S×S×S => u.2.2) eq)
    have e := zero
    rw [Fin.sum_univ_four,a,b,c] at e
    funext j
    fin_cases j <;> simp_all
  · rintro rfl
    simp only [inputDirections,Pi.zero_apply,symbol_direction_zero]

theorem fixed_flag_top (t : Assignment) (zero : ∑ j,t j=0) : fixedBy t (flagCube 6) :=
  (common_iff_fixed _ _ zero).mp (flag_top _)

#print axioms phaseHom
#print axioms fixed_flag_step
#print axioms fixed_flag_bottom
#print axioms fixed_flag_top
end
end Erdos722.EditSpectrum
