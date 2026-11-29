import Erdos722LocalPlanePartition
import Erdos722EqualPlanePresentations
import Erdos722RestrictedSimpleCharacters
import Erdos722TwoSimpleBlockCuts
import Erdos722SixtyLocalBlockCuts

/-! # Detecting two independent simple equations inside an actual point subgroup -/
namespace Erdos722.PlaneSpectrum
open Finset FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions EditSpectrum
  IndexTwoMotions IndexFourMotions
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

def simplePairs (d : ℕ) := (masks d).filter fun p => Simple p.1 ∧ Simple p.2
def simpleFamily (g : Gauge d) := (simplePairs d).image fun p => jointCut g (twoForms p)

def TwoOf {I : Type*} (m n : I → Fibre) :=
  (Simple m ∧ Simple n) ∨ (Simple m ∧ Simple (m+n)) ∨ (Simple n ∧ Simple (m+n))

theorem duals_distinct {I : Type*} {m n : I → Fibre} (nz : m≠0 ∧ n≠0 ∧ m≠n) :
    m+n≠0 ∧ m+n≠m ∧ m+n≠n := by
  have twice (t : I → Fibre) : t+t=0 := funext (fun i => fibre_double (t i))
  refine ⟨fun e => nz.2.2 (add_right_cancel (e.trans (twice n).symm)),fun e => nz.2.1 ?_,fun e => nz.1 ?_⟩
  · exact add_left_cancel (e.trans (add_zero m).symm)
  · exact add_right_cancel (e.trans (zero_add n).symm)

theorem simple_family_iff (g : Gauge d) {m n : Datum d} (mn : (m,n)∈masks d) :
    jointCut g (twoForms (m,n))∈simpleFamily g ↔ TwoOf m n := by
  obtain ⟨a,b,c⟩ := (masks_spec _).mp mn
  obtain ⟨s,t,u⟩ := duals_distinct ⟨a,b,c⟩
  constructor
  · intro h
    obtain ⟨⟨r,v⟩,p,eq⟩ := mem_image.mp h
    obtain ⟨rs,hr,hv⟩ := mem_filter.mp p
    obtain ⟨i,j⟩ := (pair_presents g mn rs).mp eq
    have ne : r≠v := ((masks_spec _).mp rs).2.2
    change Simple r at hr
    change Simple v at hv
    simp only [duals,mem_insert,mem_singleton] at i j
    unfold TwoOf
    grind
  · intro h
    have put {r v : Datum d} (rs : r≠0 ∧ v≠0 ∧ r≠v) (hr : Simple r) (hv : Simple v)
        (i : r∈duals m n) (j : v∈duals m n) : jointCut g (twoForms (m,n))∈simpleFamily g := by
      have mem := (masks_spec (r,v)).mpr rs
      exact mem_image.mpr ⟨(r,v),mem_filter.mpr ⟨mem,hr,hv⟩,(pair_presents g mn mem).mpr ⟨i,j⟩⟩
    rcases h with ⟨h,k⟩|⟨h,k⟩|⟨h,k⟩
    · exact put ⟨a,b,c⟩ h k (by simp [duals]) (by simp [duals])
    · exact put ⟨a,s,t.symm⟩ h k (by simp [duals]) (by simp [duals])
    · exact put ⟨b,s,u.symm⟩ h k (by simp [duals]) (by simp [duals])

theorem simple_family_reached (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) :
    simpleFamily g⊆reached hd (cosets g u) := by
  rintro K h
  obtain ⟨⟨a,b⟩,mem,rfl⟩ := mem_image.mp h
  obtain ⟨p,sm,sn⟩ := mem_filter.mp mem
  exact two_simple_reached hd g u p sm sn

theorem local_two_iff (g : Gauge d) (B : Block d) {a b : CharCode} (ord : ordered a b) :
    localPoints g B (a,b)∈simpleFamily g ↔ twoSimple a b=true := by
  let m := pullMask B (unpack a)
  let n := pullMask B (unpack b)
  have forms : twoForms (m,n)=(matrix a b).comp (restriction B) := by
    unfold m n twoForms
    rw [form_pull,form_pull]
    rfl
  have onto := (forms_onto (m,n)).mp (forms ▸ (ordered_onto ord).comp (restriction_onto B))
  change jointCut g ((matrix a b).comp (restriction B))∈simpleFamily g ↔ _
  rw [←forms,simple_family_iff g onto]
  simp only [TwoOf,m,n,←pull_add,pull_simple,←third_word,←simple_code,twoSimple,Bool.or_eq_true,Bool.and_eq_true]
  tauto

#print axioms simple_family_iff
#print axioms local_two_iff
end
end Erdos722.PlaneSpectrum