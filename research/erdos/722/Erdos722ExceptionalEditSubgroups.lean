import Erdos722BadSimpleEditFrames
import Erdos722SimpleOneTableCriterion

/-! # Each exceptional subgroup has exactly two ordered simple presentations -/
namespace Erdos722.EditRadius
open Equiv Finset FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions EditSpectrum
  IndexTwoMotions IndexFourMotions RigidityDistance PlaneSpectrum
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

def badFamily (g : Gauge d) := (badPairs d).image (pointFrame g)

theorem simple_bad_iff (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d))
    (K : Subgroup (Perm (Fin (4*2^d)))) : K∈badFamily g ↔ K∈simpleFamily g ∧ ¬Within hd (cosets g u) 1 K := by
  constructor
  · intro h
    obtain ⟨⟨m,n⟩,p,rfl⟩ := mem_image.mp h
    obtain ⟨sp,bad⟩ := mem_filter.mp p
    obtain ⟨mn,sm,sn⟩ := mem_filter.mp sp
    exact ⟨mem_image_of_mem _ sp,fun one => bad ((simple_one_iff hd g u mn sm sn).mp one)⟩
  · rintro ⟨h,one⟩
    obtain ⟨⟨m,n⟩,sp,rfl⟩ := mem_image.mp h
    obtain ⟨mn,sm,sn⟩ := mem_filter.mp sp
    exact mem_image.mpr ⟨(m,n),mem_filter.mpr ⟨sp,fun good => one ((simple_one_iff hd g u mn sm sn).mpr good)⟩,rfl⟩

theorem bad_family_count (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) :
    (badFamily g).card=3*(2^d-1)*(2^d-2) := by
  let f := pointFrame g
  have mapF : ((badPairs d) : Set _).MapsTo f (badFamily g) := fun _ h => mem_image_of_mem _ h
  have fibre (K) (hk : K∈badFamily g) : ((badPairs d).filter fun p => f p=K).card=2 := by
    obtain ⟨simple,notOne⟩ := (simple_bad_iff hd g u K).mp hk
    have share {m n : Datum d} (sp : (m,n)∈simplePairs d) (eq : f (m,n)=K) : ¬GoodFrame m n := by
      obtain ⟨mn,sm,sn⟩ := mem_filter.mp sp
      exact fun good => notOne (eq ▸ (simple_one_iff hd g u mn sm sn).mpr good)
    have same : (badPairs d).filter (fun p => f p=K)=(simplePairs d).filter (fun p => f p=K) := by
      ext ⟨m,n⟩
      simp only [badPairs,mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,share h.1 h.2⟩,h.2⟩⟩
    have none : (triplePairs d).filter (fun p => f p=K)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro ⟨m,n⟩ h
      obtain ⟨tr,eq⟩ := mem_filter.mp h
      obtain ⟨sp,s⟩ := mem_filter.mp tr
      exact share sp eq (Or.inl s)
    have w := weighted_fibre g simple
    change 3*((simplePairs d).filter (fun p => f p=K)).card=6+2*((triplePairs d).filter (fun p => f p=K)).card at w
    rw [none,card_empty] at w
    rw [same];omega
  have sz := card_eq_sum_card_fiberwise mapF
  rw [sum_const_nat fibre,bad_pair_count] at sz
  nlinarith only [sz]

#print axioms simple_bad_iff
#print axioms bad_family_count
end
end Erdos722.EditRadius
