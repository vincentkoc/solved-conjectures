import Green51VacantPlaneFamily

/-! # Recognizing complete affine planes from missing nonzero directions -/

open scoped Pointwise

namespace Green51OmissionHyperplaneWindow
open Finset Green51GrowingOmissionLaw Green53BasisHoles Module
open scoped Classical Pointwise

def contains_plane {d : ℕ} (A : Finset (Cube d)) : Prop :=
  ∃ (f : Form d) (c : Bit), f≠0 ∧ ∀ x, f x=c → x∈A+A

theorem contains_plane_iff {n : ℕ} (A : Finset (Cube (n+2))) :
    contains_plane A ↔ enclosed (sites n∩omitted A) := by
  have flip : ∀ a b : Bit, a≠b ↔ a=b+1 := by decide
  rw [enclosed_iff]
  constructor
  · rintro ⟨f,c,hn,full⟩
    refine ⟨f,c+1,hn,fun x hx => (flip _ _).mp fun h => ?_⟩
    exact (mem_compl.mp (mem_inter.mp hx).2) (full x h)
  · rintro ⟨f,c,hn,inside⟩
    have ne : A.Nonempty := by
      by_contra! empty
      have sub : sites n⊆fibre f c := by
        intro x hx
        apply mem_filter.mpr
        exact ⟨mem_univ _,inside x (by simpa [empty,omitted] using hx)⟩
      have h := card_le_card sub
      have full := fibre_halves hn c
      rw [sites_card] at h
      have size : Fintype.card (Cube (n+2))=4*2^n := by simp [Cube,Fintype.card_pi,ZMod.card,pow_add,mul_comm]
      rw [size] at full
      have := Nat.two_pow_pos n
      omega
    obtain ⟨a,ha⟩ := ne
    have zero : (0:Cube (n+2))∈A+A := ZModModule.add_self a ▸ add_mem_add ha ha
    refine ⟨f,c+1,hn,fun x hx => ?_⟩
    by_contra miss
    have nz : x≠0 := fun eq => miss (eq ▸ zero)
    have hc := inside x (mem_inter.mpr ⟨mem_erase.mpr ⟨nz,mem_univ _⟩,mem_compl.mpr miss⟩)
    exact ((flip _ _).mpr hx) hc

theorem enclosed_gives_affine {n : ℕ} {A : Finset (Cube (n+2))}
    (e : enclosed (sites n∩omitted A)) :
    ∃ S : AffineSubspace Bit (Cube (n+2)), (S:Set (Cube (n+2))).Nonempty ∧
      finrank Bit S.direction+1=n+2 ∧ ∀ x∈S,x∈A+A := by
  obtain ⟨f,c,hn,full⟩ := (contains_plane_iff A).mpr e
  obtain ⟨y,hy⟩ := form_onto hn c
  refine ⟨AffineSubspace.mk' y f.ker,⟨y,AffineSubspace.self_mem_mk' ..⟩,?_,?_⟩
  · have rank := f.finrank_range_add_finrank_ker
    have rn : finrank Bit (Cube (n+2))=n+2 := finrank_fin_fun ..
    rw [LinearMap.range_eq_top.mpr (form_onto hn),finrank_top,finrank_self,rn] at rank
    rw [AffineSubspace.direction_mk']
    exact (Nat.add_comm _ 1).trans rank
  · intro x hx
    have h := LinearMap.mem_ker.mp (AffineSubspace.mem_mk'.mp hx)
    change f (x-y)=0 at h
    rw [map_sub,sub_eq_zero] at h
    exact full x (h.trans hy)

end Green51OmissionHyperplaneWindow

#print axioms Green51OmissionHyperplaneWindow.contains_plane_iff
#print axioms Green51OmissionHyperplaneWindow.enclosed_gives_affine
