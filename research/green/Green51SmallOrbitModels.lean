import Green51SmallOrbitTypes
import Green51FifteenAffineOrbits

/-! # Physical insertions for the thirteen- and fourteen-point representatives -/

open Finset Green50Downsets Green51TenDimensions Green51SixteenCases Green51FourSpace
open Green51SixteenSites Green51GolayWitnesses Green51SmallOrbitTypes Green51SixteenOrbits Green51PerfectColumns
namespace Green51SmallOrbitModels
local notation "V" => Cube 11

def labels (i : Fin 5) := units ++ (![firstExtra,firstExtra,secondExtra,Green51SixteenMaximal.extra,Green51SixteenMaximal.extra] i)

def deleted (n : ℕ) : Fin 5 → List ℕ :=
  if n=13 then ![[0,1,2],[1,2,8],[0,8,128],[0,1,2],[0,1,128]]
  else ![[0,1],[1,2],[0,8],[0,1],[0,128]]

def masks (n : ℕ) (i : Fin 5) := (labels i).filter (fun x => !(deleted n i).contains x)
def model (n : ℕ) (i : Fin 5) := sites (masks n i)
def parent : Fin 5 → Finset V := ![firstSeed,firstSeed,secondSeed,Green51SixteenMaximal.seed,Green51SixteenMaximal.seed]
def degree (n : ℕ) : Fin 5 → ℕ := if n=13 then ![1078,693,462,1024,588] else ![1040,388,200,300,180]
def tenWitness := rows [4,8,16,32,64,512,1024,755,874,2021]

private theorem data {n : ℕ} (len : n=13 ∨ n=14) (i : Fin 5) :
    ((masks n i).map (decode 11)).Nodup ∧ (masks n i).all (fun v => decide (v<2^11))=true ∧
    (model n i).card=n ∧ model n i⊆parent i := by
  rcases len with rfl|rfl <;> fin_cases i <;> decide +kernel

theorem inside {n : ℕ} (len : n=13 ∨ n=14) (i : Fin 5) : model n i⊆parent i := (data len i).2.2.2

theorem valid {n : ℕ} (len : n=13 ∨ n=14) (i : Fin 5) : (model n i).card=n ∧ ¬∃p,FlatAt (model n i) p := by
  have safe : ¬∃p,FlatAt (parent i) p := by
    fin_cases i
    · exact first_type.2.1
    · exact first_type.2.1
    · exact second_type.2.1
    · exact third_type.2.1
    · exact third_type.2.1
  exact ⟨(data len i).2.2.1,fun ⟨p,h⟩ => safe ⟨p,Green51FlatSections.flat_mono (inside len i) h⟩⟩

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 18000 in
private theorem count_masks {n : ℕ} (len : n=13 ∨ n=14) (i : Fin 5) : (available (masks n i)).card=degree n i := by
  rcases len with rfl|rfl <;> fin_cases i <;> decide +kernel

theorem counts {n : ℕ} (len : n=13 ∨ n=14) (i : Fin 5) : (extensions (model n i)).card=degree n i := by
  obtain ⟨nd,lo,c,_⟩ := data len i
  have enough : 5≤(model n i).card := by omega
  exact (count_extensions (masks n i) nd (fun v hv => of_decide_eq_true (List.all_eq_true.mp lo v hv))
    enough (valid len i).2).trans (count_masks len i)

theorem marked {n : ℕ} (len : n=13 ∨ n=14) (i : Fin 5) (index : 3 ≤ i.val) :
    tenWitness⊆model n i ∧ tenWitness.card=10 ∧ syndrome tenWitness=0 := by
  rcases len with rfl|rfl <;> fin_cases i <;> first | (exfalso; revert index; decide +kernel) | decide +kernel

theorem classification {n : ℕ} (len : n=13 ∨ n=14) {A : Finset V} (size : A.card=n) (safe : ¬∃p,FlatAt A p) :
    ∃i : Fin 5, AffineCopy (model n i) A ∧ (extensions A).card=degree n i := by
  apply identify len _ _ _ (valid len) (counts len) size safe
  rcases len with rfl|rfl <;> decide +kernel

end Green51SmallOrbitModels
#print axioms Green51SmallOrbitModels.classification
#print axioms Green51SmallOrbitModels.marked
