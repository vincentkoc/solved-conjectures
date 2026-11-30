import Green51SparseMaskCertificates

/-! # Selecting three unblocked directions in characteristic two -/

open scoped Pointwise

open Finset
open scoped Classical Pointwise

namespace Green51ExactMasks

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

def slope (m : K) : (K × K) →+ K where
  toFun z := z.2 - m*z.1
  map_zero' := by simp
  map_add' a b := by simp only [Prod.fst_add,Prod.snd_add,mul_add]; abel

theorem slope_coordinates (m : Fin 3 ↪ K) : Coordinates (fun i => slope (m i)) := by
  intro i j ij
  have ne : m j - m i ≠ 0 := sub_ne_zero.mpr (fun eq => ij (m.injective eq.symm))
  apply (Fintype.bijective_iff_surjective_and_card _).2
  refine ⟨?_,rfl⟩
  rintro ⟨a,b⟩
  let x := (a-b)/(m j - m i)
  refine ⟨(x,a+m i*x),Prod.ext ?_ ?_⟩
  · change a+m i*x-m i*x = a
    ring
  · change a+m i*x-m j*x = b
    have eq : x*(m j-m i) = a-b := div_mul_cancel₀ _ ne
    linear_combination -eq

theorem clean_slopes (D : Finset (K × K)) (zero : 0 ∉ D)
    (space : D.card + 3 ≤ Fintype.card K) :
    ∃ m : Fin 3 ↪ K,∀ i d,d ∈ D → slope (m i) d ≠ 0 := by
  classical
  let bad := D.image (fun d => d.2/d.1)
  have card : Fintype.card (Fin 3) ≤ Fintype.card ↥(badᶜ) := by
    have sz : bad.card ≤ D.card := card_image_le
    rw [Fintype.card_fin,Fintype.card_coe,Finset.card_compl]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le card
  let m : Fin 3 ↪ K := e.trans (Function.Embedding.subtype _)
  refine ⟨m,?_⟩
  intro i d hd eq
  change d.2 - m i*d.1 = 0 at eq
  have h := sub_eq_zero.mp eq
  have nz : d.1 ≠ 0 := by
    intro z
    have dz : d = 0 := Prod.ext z (by change d.2 = 0; simpa only [z,mul_zero] using h)
    exact zero (dz ▸ hd)
  have outside : m i ∉ bad := mem_compl.mp (e i).property
  exact outside (mem_image.mpr ⟨d,hd,(div_eq_iff nz).mpr h⟩)

theorem plane_seed [CharP K 2] (D : Finset (K × K)) (zero : 0 ∉ D)
    (space : D.card + 3 ≤ Fintype.card K)
    (room : 2 * D.card * (3 * Fintype.card K + 96 * D.card^2) < (Fintype.card K)^2) :
    ∃ W : Finset (K × K),W+W = Dᶜ ∧ W.card ≤ 3 * Fintype.card K + 96 * D.card^2 := by
  obtain ⟨m,miss⟩ := clean_slopes D zero space
  exact exact_seed (fun x => Prod.ext (CharTwo.add_self_eq_zero x.1) (CharTwo.add_self_eq_zero x.2))
    (slope_coordinates m) D miss (by simpa only [Fintype.card_prod,pow_two] using room)

end Green51ExactMasks

#print axioms Green51ExactMasks.slope_coordinates
#print axioms Green51ExactMasks.clean_slopes
#print axioms Green51ExactMasks.plane_seed
