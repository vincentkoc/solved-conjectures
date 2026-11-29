import Erdos722LabelledGroupCoordinates
import Erdos722FiniteProfileSums

/-! # Exact censuses by subgroup index and minimum edit distance of Steiner quadruple fillings -/
namespace Erdos722.SlopeCensus
open Equiv Module Finset ThreeColourRows FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport
  MaximalMotions EditSpectrum IndexTwoMotions RigidityDistance SlopeEdits DiagonalPeriods
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

def groupKey (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) (H : Attainable hd g u) :=
  key ((labelledGroups hd g u).symm H)

def editNumbers (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) (H : Attainable hd g u) : Set ℕ :=
  {n | ∃ b : AllFillings d,(changed (cosets g u) b).card=n ∧ automorphisms (design d hd b)=H.1}

theorem group_stratum (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) (q : Key) :
    Nat.card {H : Attainable hd g u // groupKey hd g u H=q}=multiplicity d q := by
  let e := labelledGroups hd g u
  let fibre : {H // groupKey hd g u H=q} ≃ {z : Coordinates d // key z=q} :=
    e.symm.subtypeEquiv fun _ => Iff.rfl
  exact (Nat.card_congr fibre).trans (key_card q)

theorem group_geometry (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) (H : Attainable hd g u) :
    H.1.relIndex (automorphisms (design d hd (cosets g u)))=2^rankKey (groupKey hd g u H) ∧
      IsLeast (editNumbers hd g u H) (costKey (groupKey hd g u H)) := by
  obtain ⟨z,rfl⟩ := (labelledGroups hd g u).surjective H
  have geo := profile_geometry z
  have least := (exact_row_distance hd g u (allRows d z).2).1
  rw [groupKey,Equiv.symm_apply_apply]
  constructor
  · rw [labelled_group,row_relative_index,geo.1]
  · change IsLeast {n | ∃ b : AllFillings d,(changed (cosets g u) b).card=n ∧
        automorphisms (design d hd b)=((labelledGroups hd g u) z).1} _
    rw [labelled_group,←geo.2]
    exact least

theorem group_selection (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) (select : Key → Bool) :
    Nat.card {H : Attainable hd g u // select (groupKey hd g u H)=true}=selectedCount d select := by
  let e := (labelledGroups hd g u).symm
  exact (Nat.card_congr (e.subtypeEquiv (p:=fun H => select (groupKey hd g u H)=true)
    (q:=fun z => select (key z)=true) (fun _ => Iff.rfl))).trans (selected_card d select)

theorem index_distance_census (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) (r m : ℕ) :
    Nat.card {H : Attainable hd g u // H.1.relIndex (automorphisms (design d hd (cosets g u)))=2^r ∧
        IsLeast (editNumbers hd g u H) m} = selectedCount d (fun q => decide (rankKey q=r ∧ costKey q=m)) := by
  have eq (H : Attainable hd g u) :
      (H.1.relIndex (automorphisms (design d hd (cosets g u)))=2^r ∧ IsLeast (editNumbers hd g u H) m) ↔
      decide (rankKey (groupKey hd g u H)=r ∧ costKey (groupKey hd g u H)=m)=true := by
    obtain ⟨index,least⟩ := group_geometry hd g u H
    rw [index,decide_eq_true_eq,Nat.pow_right_inj (by decide : 2≤2)]
    exact and_congr_right fun _ => ⟨fun h => least.unique h,fun e => e ▸ least⟩
  exact (Nat.card_congr (Equiv.subtypeEquivRight eq)).trans (group_selection hd g u (fun q => decide (rankKey q=r ∧ costKey q=m)))

theorem distance_census (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) (m : ℕ) :
    Nat.card {H : Attainable hd g u // IsLeast (editNumbers hd g u H) m} =
      selectedCount d (fun q => decide (costKey q=m)) := by
  have eq (H : Attainable hd g u) : IsLeast (editNumbers hd g u H) m ↔ decide (costKey (groupKey hd g u H)=m)=true := by
    have least := (group_geometry hd g u H).2
    rw [decide_eq_true_eq]
    exact ⟨fun h => least.unique h,fun e => e ▸ least⟩
  exact (Nat.card_congr (Equiv.subtypeEquivRight eq)).trans (group_selection hd g u (fun q => decide (costKey q=m)))

theorem total_census (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) :
    Nat.card (Attainable hd g u)=selectedCount d (fun _ => true) := by
  let e : Attainable hd g u ≃ {H : Attainable hd g u // (fun _ : Key => true) (groupKey hd g u H)=true} :=
    ⟨fun H => ⟨H,rfl⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
  exact (Nat.card_congr e).trans (group_selection hd g u (fun _ => true))

#print axioms group_stratum
#print axioms group_geometry
#print axioms index_distance_census
#print axioms distance_census
#print axioms total_census
end
end Erdos722.SlopeCensus
