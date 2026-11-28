import Green51CompletionTable
import Green51TwentyCodeOrbits

/-! # Twenty-point affine orbit types reached by one-point extensions -/

open Finset Green50Downsets Green51FrameRows Green51FrameMaps Green51FrameCatalogue
open Green51FrameTables Green51CompletionRows Green51ExtensionBits Green51FrameObstructions
open Green51SystematicChecks Green51TwentyLabelCount Green51TwentyCodeModels
open Green51EffectiveTwenty Green51FrameExtension Green51TwentyOrbitClassification
namespace Green51CompletionModels
local notation "V" => Cube 12

/-- The indices of maximum avoiding sets reached by adjoining one point. -/
noncomputable def parents (A : Finset V) : Finset (Fin 21) := by
  classical exact surviving.filter (fun k => ∃ y∉A, SameOrbit (insert y A) (labelSet k))

private theorem transport {A B : Finset V} (rel : SameOrbit A B) (x : V) (hx : x∉A) :
    ∃ y∉B, SameOrbit (insert x A) (insert y B) := by
  obtain ⟨g,t,rfl⟩ := rel
  have inj : Function.Injective (fun z => g z+t) := fun _ _ h => g.injective (add_right_cancel h)
  refine ⟨g x+t,?_,g,t,image_insert ..⟩
  rintro mem
  obtain ⟨u,hu,eq⟩ := mem_image.mp mem
  exact hx (inj eq ▸ hu)

theorem parents_congr {A B : Finset V} (rel : SameOrbit A B) : parents A=parents B := by
  classical
  have sub {P Q : Finset V} (h : SameOrbit P Q) : parents P⊆parents Q := by
    intro k hk
    obtain ⟨good,x,fresh,ext⟩ := mem_filter.mp hk
    obtain ⟨y,hy,aug⟩ := transport h x fresh
    exact mem_filter.mpr ⟨good,y,hy,orbit_trans (reverse_orbit aug) ext⟩
  exact Subset.antisymm (sub rel) (sub (reverse_orbit rel))

theorem completions_card_congr {A B : Finset V} (rel : SameOrbit A B) :
    (completions A).card=(completions B).card := by
  classical
  have le {P Q : Finset V} (h : SameOrbit P Q) : (completions P).card≤(completions Q).card := by
    obtain ⟨g,t,rfl⟩ := h
    let f (z : V) := g z+t
    have inj : Function.Injective f := fun _ _ eq => g.injective (add_right_cancel eq)
    apply card_le_card_of_injOn f _ inj.injOn
    intro x h
    obtain ⟨fresh,ext⟩ := (mem_filter.mp h).2
    have aug : SameOrbit (insert x P) (insert (f x) (P.image f)) := ⟨g,t,image_insert ..⟩
    refine mem_filter.mpr ⟨mem_univ _,?_,(extremal_iff aug).mp ext⟩
    rintro mem
    obtain ⟨u,hu,eq⟩ := mem_image.mp mem
    exact fresh (inj eq ▸ hu)
  exact Nat.le_antisymm (le rel) (le (reverse_orbit rel))

def index (d : ℕ) : Fin 21 := destination ⟨(d-1)%21,Nat.mod_lt _ (by decide)⟩

private def target (d : ℕ) := sites (labels ((models 7).getD d []))

private theorem identifies {d : ℕ} (on : terminal d=true) (low : d<(models 7).length) :
    SameOrbit (target d) (labelSet (index d)) := by
  cases d with
  | zero => exact False.elim ((by decide : terminal 0≠true) on)
  | succ j =>
    have len : (models 7).length=22 := by decide
    have hj : j<21 := by omega
    simpa only [target,index,Nat.add_sub_cancel,Nat.mod_eq_of_lt hj] using
      terminal_orbit (⟨j,hj⟩ : Fin 21)

def rootTypes (rs : List Extension) : Finset (Fin 21) :=
  ((rs.filter (fun r => terminal r.dest)).map (fun r => index r.dest)).toFinset

theorem model_card (i : Fin 23) (e : Evidence (extra i) (models 7)) : (model i).card=19 := by
  have unique := e.distinct.map_on (fun x hx y hy eq => decode_injective (n:=12)
    (of_decide_eq_true (List.all_eq_true.mp e.bounded x hx))
    (of_decide_eq_true (List.all_eq_true.mp e.bounded y hy)) eq)
  exact (List.toFinset_card_of_nodup unique).trans ((List.length_map ..).trans
    ((show ∀ j : Fin 23,(labels (extra j)).length=19 by decide +kernel) i))

theorem types_from_row (i : Fin 23) (e : Evidence (extra i) (models 7)) :
    parents (model i)=rootTypes e.roots := by
  classical
  have data (r : Extension) (h : r∈e.roots) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp e.images r h)
  have low (r : Extension) (h : r∈e.roots) : r.dest<(models 7).length := of_decide_eq_true (data r h).1
  have root (r : Extension) (h : r∈e.roots) :
      SameOrbit (insert (point 12 r.x) (model i)) (target r.dest) := by
    have found : Reach (labels (extra i)) [target r.dest] r.x :=
      representative (of_decide_eq_true (data r h).2) (spanning _) (List.mem_singleton_self _)
    obtain ⟨C,hC,rel⟩ := found
    exact List.mem_singleton.mp hC ▸ rel
  ext k
  constructor
  · intro hk
    obtain ⟨good,y,fresh,rel⟩ := mem_filter.mp hk
    have valid : Extremal (labelSet k) := ⟨by simp [labelSet,card_image_of_injective _ (injective_site _)],
      (avoids k).mpr good⟩
    have ext := (extremal_iff rel).mpr valid
    let targets := e.roots.map (fun r => target r.dest)
    have reach : ∃ C∈targets,SameOrbit (insert y (model i)) C := by
      apply complete (spanning (extra i)) _ _ _ e.cover y fresh ext.2
      · exact e.distinct.map_on (fun x hx z hz eq => decode_injective (n:=12)
          (of_decide_eq_true (List.all_eq_true.mp e.bounded x hx))
          (of_decide_eq_true (List.all_eq_true.mp e.bounded z hz)) eq)
      · intro m hm
        obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hm
        exact of_decide_eq_true (List.all_eq_true.mp e.auto c hc)
      · intro x hx
        obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
        exact ⟨_,List.mem_map.mpr ⟨r,hr,rfl⟩,root r hr⟩
    obtain ⟨C,hC,toC⟩ := reach
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hC
    have on := (terminal_iff r.dest (low r hr)).mp ((extremal_iff toC).mp ext)
    have eq := orbit_index (orbit_trans (reverse_orbit rel) (orbit_trans toC (identifies on (low r hr))))
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hr,on⟩,eq.symm⟩)
  · intro hk
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
    obtain ⟨member,on⟩ := List.mem_filter.mp hr
    have ext := (terminal_iff r.dest (low r member)).mpr on
    have dest := identifies on (low r member)
    have aug := root r member
    have size := ((extremal_iff aug).mpr ext).1
    refine mem_filter.mpr ⟨(avoids _).mp ((extremal_iff dest).mp ext).2,_,?_,orbit_trans aug dest⟩
    intro old
    rw [insert_eq_of_mem old,model_card i e] at size
    contradiction

end Green51CompletionModels
#print axioms Green51CompletionModels.parents_congr
#print axioms Green51CompletionModels.completions_card_congr
#print axioms Green51CompletionModels.model_card
#print axioms Green51CompletionModels.types_from_row
