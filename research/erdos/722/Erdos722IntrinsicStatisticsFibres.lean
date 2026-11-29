import Erdos722ConjugacyClassStatistics

/-! # Order, centralizer and edit data of a literal unmarked point group -/
namespace Erdos722.ConjugacyMultiplicity
open Equiv Module Finset FourPoint QuadCompletion QuadSwitch LatinFillings MaximalMotions
  EditSpectrum IndexTwoMotions RigidityDistance PathTransport ThreeColourRows SlopeCensus MotionNormalizer
  ConjugacyCensus SteinerConjugacy
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ} (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d))

def centralSize (H : Attainable hd g u) :=
  Nat.card (Subgroup.centralizer (H.1 : Set (Perm (Fin (4*2^d)))))

def HasStatistics (H : Attainable hd g u) (o c e : ℕ) : Prop :=
  Nat.card H.1=o ∧ centralSize hd g u H=c ∧ IsLeast (editSizes hd g u H) e

theorem intrinsic_data (H : Attainable hd g u) :
    let p := (groupCode hd g u H).1
    Nat.card H.1*2^indexExponent p=4^(d+1) ∧ centralSize hd g u H=centralOrder d p.core ∧
      IsLeast (editSizes hd g u H) (editCount p) := by
  obtain ⟨z,rfl⟩ := (labelledGroups hd g u).surjective H
  simp only [groupCode,Equiv.symm_apply_apply]
  obtain ⟨rk,cost⟩ := read_geometry z
  rcases keyEq : key z with ⟨k,a,b,c,h⟩
  have kdim : dim z.1=k := congrArg Prod.fst keyEq
  have core := (read_key z keyEq).1
  let H := labelledGroups hd g u z
  have index : H.1.relIndex (automorphisms (design d hd (cosets g u)))=2^indexExponent (code z).1 := by
    dsimp only [H]
    rw [labelled_group,row_relative_index,rk]
  have total := Subgroup.relIndex_mul_relIndex (⊥ : Subgroup (Perm (Fin (4*2^d)))) H.1
    (automorphisms (design d hd (cosets g u))) bot_le H.2.1
  rw [Subgroup.relIndex_bot_left,Subgroup.relIndex_bot_left,index,coset_group_order] at total
  refine ⟨total,?_,?_⟩
  · rw [centralSize,attainable_centralizer,kdim,core]
  · unfold editSizes
    rw [labelled_group,←cost]
    exact (ThreeColourRows.exact_row_distance hd g u (allRows d z).2).1

theorem stats_iff (H : Attainable hd g u) (o c e : ℕ) :
    HasStatistics hd g u H o c e ↔
      o*2^indexExponent (groupCode hd g u H).1=4^(d+1) ∧
      c=centralOrder d (groupCode hd g u H).1.core ∧ e=editCount (groupCode hd g u H).1 := by
  obtain ⟨mass,cent,dist⟩ := intrinsic_data hd g u H
  constructor
  · rintro ⟨rfl,rfl,h⟩
    exact ⟨mass,cent,h.unique dist⟩
  · rintro ⟨m,c',rfl⟩
    exact ⟨Nat.eq_of_mul_eq_mul_right (by positivity) (mass.trans m.symm),cent.trans c'.symm,dist⟩

theorem code_core_le (p : Slice d) : p.1.core≤d := by
  have h := p.2
  dsimp [weight] at h
  omega

theorem same_statistics (H K : Attainable hd g u) :
    (∃ o c e,HasStatistics hd g u H o c e ∧ HasStatistics hd g u K o c e) ↔
      (groupCode hd g u H).1.core=(groupCode hd g u K).1.core ∧
      axisSum (groupCode hd g u H).1=axisSum (groupCode hd g u K).1 ∧
      editCount (groupCode hd g u H).1=editCount (groupCode hd g u K).1 := by
  constructor
  · rintro ⟨o,c,e,h,k⟩
    obtain ⟨oh,ch,eh⟩ := (stats_iff hd g u H ..).mp h
    obtain ⟨ok,ck,ek⟩ := (stats_iff hd g u K ..).mp k
    have op : 0<o := by
      by_contra! z
      have : o=0 := by omega
      simp only [this,Nat.zero_mul] at oh
      exact (by positivity : 0<4^(d+1)).ne oh
    have core := centralOrder_injective (code_core_le _) (code_core_le _) (ch.symm.trans ck)
    have powers := Nat.eq_of_mul_eq_mul_left op (oh.trans ok.symm)
    have rk := (Nat.pow_right_injective (by decide : 2≤2)) powers
    dsimp [indexExponent] at rk
    exact ⟨core,by omega,eh.symm.trans ek⟩
  · rintro ⟨core,rk,edit⟩
    obtain ⟨mass,cent,dist⟩ := intrinsic_data hd g u H
    refine ⟨Nat.card H.1,centralSize hd g u H,editCount (groupCode hd g u H).1,⟨rfl,rfl,dist⟩,?_⟩
    apply (stats_iff hd g u K ..).mpr
    rw [indexExponent] at mass ⊢
    exact ⟨by rwa [←core,←rk],by rwa [←core],edit⟩

#print axioms intrinsic_data
#print axioms stats_iff
#print axioms same_statistics
end
end Erdos722.ConjugacyMultiplicity
