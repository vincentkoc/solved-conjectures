import Green51SmallGreedy
import Green51SeventeenAffineCount
import Green51SixteenAffineOrbits

/-! # Passing from a large extendable subset to a shortened Golay configuration -/

open Finset Green50Downsets Green51TenDimensions Green51SixteenSites Green51SixteenOrbits
open Green51PerfectColumns Green51SixteenPhysical Green51GolayWitnesses Green51ElevenDeletions
open scoped Classical
namespace Green51SmallCompletion
local notation "F" => ZMod 2
local notation "V" => Cube 11

def Fits (A : Finset V) : Prop := ∃(g : V ≃ₗ[F] V) (t : V), A⊆shortened.image (fun x => g x+t)

theorem fits_mono {A B : Finset V} (sub : A⊆B) (h : Fits B) : Fits A := by
  obtain ⟨g,t,inc⟩ := h;exact ⟨g,t,sub.trans inc⟩

theorem fits_copy {A B : Finset V} (h : AffineCopy A B) (ha : Fits A) : Fits B := by
  obtain ⟨k,u,rfl⟩ := h
  obtain ⟨g,t,inc⟩ := ha
  refine ⟨g.trans k,k t+u,?_⟩
  have eq := image_mono (fun x => k x+u) inc
  simpa only [image_image,Function.comp_def,map_add,add_assoc,LinearEquiv.trans_apply] using eq

theorem safe_of_clean {A : Finset V} (h : Clean A) (size : 5≤A.card) : ¬∃p,FlatAt A p := by
  intro bad
  rcases (Green51AffineRankTest.affine_iff A size).mp bad with ⟨S,sub,c,z⟩|⟨S,sub,c,z,_⟩
  · apply h S sub _ z
    rcases c with c|c <;> simp [c]
  · exact h S sub (by simp [c]) z

theorem clean_tens {A : Finset V} (h : Clean A) : (subsets A 10).card=0 := by
  apply card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)
  intro S hit
  obtain ⟨sz,z⟩ := mem_filter.mp hit
  obtain ⟨sub,c⟩ := mem_powersetCard.mp sz
  exact h S sub (by simp [c]) z

theorem clean_excludes_mark {A B T : Finset V} (h : AffineCopy B A) (clean : Clean A)
    (inc : T⊆B) (size : T.card=10) (zero : syndrome T=0) : False := by
  obtain ⟨g,t,rfl⟩ := h
  have eq := (affine_subset_count B g t 10 (by decide)).symm.trans (clean_tens clean)
  have hit : 0<(subsets B 10).card := card_pos.mpr ⟨T,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨inc,size⟩,zero⟩⟩
  omega

theorem from_eighteen {B : Finset V} (size : B.card=18) (safe : ¬∃p,FlatAt B p) : Fits B := by
  obtain ⟨⟨g,t⟩,eq⟩ := (Green51ElevenCone.classification B).mp ⟨size,safe⟩
  exact ⟨g,t,eq.ge⟩

theorem from_seventeen {B : Finset V} (size : B.card=17) (safe : ¬∃p,FlatAt B p) : Fits B := by
  have ex := twelve size safe
  obtain ⟨x,hit⟩ := card_pos.mp (show 0<(good B).card by omega)
  obtain ⟨fresh,ok⟩ := (good_iff size x).mp hit
  exact fits_mono (subset_insert x B) (from_eighteen (by rw [card_insert_of_notMem fresh,size]) ok)

theorem from_sixteen {B : Finset V} (size : B.card=16) (pos : 0<(extensions B).card) : Fits B := by
  obtain ⟨x,hx⟩ := card_pos.mp pos
  obtain ⟨fresh,ok⟩ := (mem_filter.mp hx).2
  exact fits_mono (subset_insert x B) (from_seventeen (by rw [card_insert_of_notMem fresh,size]) ok)

theorem fits_clean {A : Finset V} (h : Fits A) : Clean A := by
  obtain ⟨g,t,inc⟩ := h
  apply clean_mono inc
  let B := shortened.image (fun x => g x+t)
  obtain ⟨sz,safe⟩ := (Green51ElevenCone.classification B).mpr ⟨(g,t),rfl⟩
  have enough : 5≤B.card := by omega
  intro T sub c zero
  change T⊆B at sub
  simp only [mem_insert,mem_singleton] at c
  rcases c with four|six|ten|sixteen
  · exact safe ((Green51AffineRankTest.affine_iff B enough).mpr (Or.inl ⟨T,sub,Or.inl four,zero⟩))
  · exact safe ((Green51AffineRankTest.affine_iff B enough).mpr (Or.inl ⟨T,sub,Or.inr six,zero⟩))
  · obtain ⟨x,hx,out⟩ := exists_mem_notMem_of_card_lt_card (show T.card<B.card by omega)
    have safe' : ¬∃p,FlatAt (B.erase x) p := fun ⟨p,bad⟩ => safe ⟨p,Green51FlatSections.flat_mono (erase_subset _ _) bad⟩
    have no := no_tens (show (B.erase x).card=17 by rw [card_erase_of_mem hx,sz]) safe'
    have hit : T∈Green51SeventeenSpectrum.tens (B.erase x) := mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨fun y hy => mem_erase.mpr ⟨fun eq => out (eq ▸ hy),sub hy⟩,ten⟩,zero⟩
    rw [no] at hit
    exact notMem_empty _ hit
  · exact safe ((Green51AffineRankTest.affine_iff B enough).mpr (Or.inr ⟨T,sub,sixteen,zero,
      by simpa [Cube] using Submodule.finrank_le (Green51PairedTypes.directions T)⟩))

end Green51SmallCompletion
#print axioms Green51SmallCompletion.fits_clean
