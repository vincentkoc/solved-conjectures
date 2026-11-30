import Green51MixedSumsetFrequencies

/-! # Uniform exceptional probabilities over individual prescribed summands -/

open scoped Pointwise

open Finset Filter Topology Real Green51CrossSumProfiles
namespace Green51SharpMixedMenus
open scoped Classical Pointwise
variable {G : Type*} [AddGroup G] [DecidableEq G] [Fintype G]

noncomputable def single_count (A : Finset G) (t : ℕ) (lam ε : ℝ) :=
  (mixed_failures {A} t lam ε).card

noncomputable def worst_template (G : Type*) [AddGroup G] [DecidableEq G] [Fintype G] (a t : ℕ) (lam ε : ℝ) : Finset G :=
  if live : (univ.powersetCard a : Finset (Finset G)).Nonempty then
    Classical.choose (exists_max_image (univ.powersetCard a) (fun A => single_count A t lam ε) live)
  else ∅

theorem worst_spec {a t : ℕ} (lam ε : ℝ) (room : a≤Fintype.card G) :
    (worst_template G a t lam ε).card=a ∧
    ∀ A : Finset G,A.card=a → single_count A t lam ε≤ single_count (worst_template G a t lam ε) t lam ε := by
  classical
  have live : (univ.powersetCard a : Finset (Finset G)).Nonempty := by
    rw [←card_pos,card_powersetCard,card_univ];exact Nat.choose_pos room
  have w := Classical.choose_spec (exists_max_image (univ.powersetCard a) (fun A => single_count A t lam ε) live)
  simp only [worst_template,dif_pos live]
  exact ⟨(mem_powersetCard.mp w.1).2,fun A h => w.2 A (mem_powersetCard.mpr ⟨subset_univ _,h⟩)⟩

theorem worst_rate {G : ℕ→Type*} [∀ k,AddGroup (G k)] [∀ k,DecidableEq (G k)] [∀ k,Fintype (G k)]
    (a t : ℕ→ℕ) {lam ε : ℝ} (hl : 0≤lam) (ep : 0<ε)
    (gn : Tendsto (fun k => Fintype.card (G k)) atTop atTop) (ga : Tendsto a atTop atTop) (gt : Tendsto t atTop atTop)
    (room : ∀ᶠ k in atTop,a k≤Fintype.card (G k) ∧ t k≤Fintype.card (G k))
    (mass : Tendsto (fun k => (a k:ℝ)*t k/Fintype.card (G k)) atTop (𝓝 lam)) :
    Tendsto (fun k => (single_count (worst_template (G k) (a k) (t k) lam ε) (t k) lam ε:ℝ)/
      ((Fintype.card (G k)).choose (t k):ℝ)) atTop (𝓝 0) := by
  let W k := worst_template (G k) (a k) (t k) lam ε
  have size : ∀ᶠ k in atTop,∀ A∈({W k} : Finset (Finset (G k))),A.card=a k := by
    filter_upwards [room] with k ok
    intro A hA;rw [mem_singleton.mp hA]
    exact (worst_spec lam ε ok.1).1
  have den : Tendsto (fun k => (t k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp gt
  have ent := (tendsto_const_nhds (x:=log (1+1:ℝ))).div_atTop den
  exact original (fun k => {W k}) a t hl ep gn ga gt room size mass (by simpa using ent)

end Green51SharpMixedMenus

#print axioms Green51SharpMixedMenus.single_count
#print axioms Green51SharpMixedMenus.worst_template
#print axioms Green51SharpMixedMenus.worst_spec
#print axioms Green51SharpMixedMenus.worst_rate
