import Green51FrameCatalogue
import Green51TwentyLabelCount

/-! # Following selected destinations in a certified frame extension -/

open Finset Green50Downsets Green51FrameTables Green51FrameRows Green51ExtensionBits
open Green51FrameGrowth Green51FrameMaps Green51TwentyLabelCount Green51FrameExtension
open Green51FrameObstructions Green51SystematicChecks Green51TenDimensions Green51TwentyOrbitClassification
namespace Green51CompletionRows

def selected (next : List (List ℕ)) (pick : ℕ → Bool) :=
  ((List.range next.length).filter pick).map (fun d => sites (labels (next.getD d [])))

def marked (rs : List Extension) (pick : ℕ → Bool) :=
  (rs.filter (fun r => pick r.dest)).map Extension.x

theorem reaches {extra : List ℕ} {next : List (List ℕ)} (gens : List ℕ)
    (rs : List Extension) (tape : List (ℕ × ℕ)) (pick : ℕ → Bool)
    (auto : gens.all (fun c => imageOK (labels extra) (labels extra) (matrix (labels extra) c))=true)
    (reps : rs.all (rootOK (labels extra) next)=true) :
    ∀ x,(run (gens.map (matrix (labels extra))) tape (bits (marked rs pick))).testBit x=true →
      Reach (labels extra) (selected next pick) x := by
  apply run_sound
  · intro m hm
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hm
    exact propagate (spanning extra) _ (of_decide_eq_true (List.all_eq_true.mp auto c hc))
  · intro x hx
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ((bits_spec _ _).mp hx)
    obtain ⟨member,keep⟩ := List.mem_filter.mp hr
    obtain ⟨low,ok⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp reps r member)
    apply representative (of_decide_eq_true ok) (spanning _)
    exact List.mem_map.mpr ⟨r.dest,List.mem_filter.mpr ⟨List.mem_range.mpr (of_decide_eq_true low),keep⟩,rfl⟩

theorem extremal_iff {A B : Finset (Cube 12)} (rel : SameOrbit A B) : Extremal A ↔ Extremal B := by
  have one {P Q : Finset (Cube 12)} (r : SameOrbit P Q) (h : Extremal P) : Extremal Q := by
    refine ⟨?_,preserves_avoidance r h.2⟩
    obtain ⟨g,t,rfl⟩ := r
    exact (card_image_of_injective _ (fun _ _ e => g.injective (add_right_cancel e))).trans h.1
  exact ⟨one rel,one (reverse_orbit rel)⟩

noncomputable def completions (A : Finset (Cube 12)) : Finset (Cube 12) := by
  classical exact univ.filter (fun y => y∉A ∧ Extremal (insert y A))

def traced (extra gens : List ℕ) (rs : List Extension) (tape : List (ℕ × ℕ)) (pick : ℕ→Bool) :=
  run (gens.map (matrix (labels extra))) tape (bits (marked rs pick))

theorem read {extra : List ℕ} {next : List (List ℕ)} (gens : List ℕ)
    (rs : List Extension) (tape : List (ℕ × ℕ)) (pick : ℕ → Bool) (result : List ℕ)
    (clas : ∀ i<next.length,Extremal (sites (labels (next.getD i []))) ↔ pick i=true)
    (auto : gens.all (fun c => imageOK (labels extra) (labels extra) (matrix (labels extra) c))=true)
    (reps : rs.all (rootOK (labels extra) next)=true)
    (nd : ((labels extra).map (point 12)).Nodup) (size : (sites (labels extra)).card=19)
    (yes : traced extra gens rs tape pick=bits result)
    (all : (bits (forbidden (labels extra)) ||| bits result) |||
      traced extra gens rs tape (fun i => !(pick i))=2^4096-1) :
    completions (sites (labels extra))=sites result := by
  classical
  let A := sites (labels extra)
  have follow (f : ℕ→Bool) (i : ℕ) (h : (traced extra gens rs tape f).testBit i=true) :
      ∃ j<next.length,f j=true ∧ SameOrbit (insert (point 12 i) A) (sites (labels (next.getD j []))) := by
    obtain ⟨C,member,rel⟩ := reaches gens rs tape f auto reps i h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp member
    obtain ⟨hr,hf⟩ := List.mem_filter.mp hj
    exact ⟨j,List.mem_range.mp hr,hf,rel⟩
  ext y
  constructor
  · intro h
    obtain ⟨fresh,e⟩ := (mem_filter.mp h).2
    let i := Green51FourSpace.encode y
    have decode : point 12 i=y := Green51FourSpace.decode_encode y
    have hit : (bits result).testBit i=true := by
      cases v : (bits result).testBit i
      · have missing := outside (labels extra) nd i (decode ▸ fresh) (by omega) (decode ▸ e.2)
        have bit : (bits (forbidden (labels extra))).testBit i=false :=
          Bool.eq_false_iff.mpr (fun g => missing ((bits_spec _ _).mp g))
        have absent : (bits (forbidden (labels extra)) ||| bits result).testBit i=false := by
          simp [Nat.testBit_or,bit,v]
        obtain ⟨j,low,off,rel⟩ := follow _ i (exhaustive all i (Green51FourSpace.encode_lt y) absent)
        have on := (clas j low).mp ((extremal_iff rel).mp (decode ▸ e))
        simp [on] at off
      · rfl
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨i,(bits_spec _ _).mp hit,decode⟩)
  · intro hy
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
    obtain ⟨j,low,on,rel⟩ := follow pick i (yes ▸ (bits_spec _ _).mpr hi)
    have e := (extremal_iff rel).mpr ((clas j low).mpr on)
    refine mem_filter.mpr ⟨mem_univ _,?_,e⟩
    intro old
    have card := e.1
    rw [insert_eq_of_mem old] at card
    omega

end Green51CompletionRows
#print axioms Green51CompletionRows.read