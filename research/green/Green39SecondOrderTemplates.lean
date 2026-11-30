import Green39ShiftedSliceComparison
import Green39BernoulliTranslateBound
import Green39QuotientHitLaw
import Green39TypicalDifferenceSet

/-! # A finite upper bound for all templates and a matching cyclic subgroup model -/

open Real Finset Green39IndependentSliceProbability Green39ShiftedSliceComparison
open Green39IndependentHitting Green39WeightedSubsetAverage Green39TypicalDifferenceSet
open scoped Pointwise Classical

namespace Green39SecondOrderTemplates

variable {G : Type*} [Fintype G] [AddCommGroup G]

theorem mono (T : Finset G) : Monotone (fun A : Finset G => A+T=univ) := by
  intro A B inc cov
  apply univ_subset_iff.mp
  rw [←cov]
  exact Finset.add_subset_add_right inc

theorem upper_estimate {k m : ℕ} (T : Finset G) (fit : k≤Fintype.card G)
    (mp : 0 < m) (mn : m≤Fintype.card G) (cap : T.card ≤ m) {p q D : ℝ}
    (pp : 0<p) (qp : 0<q) (norm : p+q=1) (dp : 0<D) (shift : k+D≤(Fintype.card G:ℝ)*p) :
    chance (fun A => A+T=univ) k ≤ exp (-((Fintype.card G:ℝ)/m*q^m))+
      (Fintype.card G:ℝ)*p*q/D^2 := by
  obtain ⟨W,inc,_,card⟩ := exists_subsuperset_card_eq (subset_univ T) cap (by simpa using mn)
  have sub := chance_mono k (P:=fun A => A+T=univ) (Q:=fun A => A+W=univ) (by
    intro A cov
    apply univ_subset_iff.mp
    rw [←cov]
    exact Finset.add_subset_add_left inc)
  have first := upper (mono W) fit pp.le qp.le norm dp shift
  have second := Green39BernoulliTranslateBound.covering W (card_pos.mp (card ▸ mp)) pp qp norm
  rw [card] at second
  apply sub.trans (first.trans (add_le_add second (le_refl _))) |>.trans_eq
  congr 2
  ring

theorem subgroup_estimate {b m : ℕ} [NeZero b] [NeZero (b*m)] (bp : 0<b) :
    ∃ T : Finset (ZMod (b*m)), T.card=m ∧ ∀ (k : ℕ), k≤b*m → ∀ p q D : ℝ, 0≤p → 0≤q → p+q=1 → 0<D →
      (b*m:ℕ)*p+D≤k → (1-q^m)^b-(b*m:ℕ)*p*q/D^2 ≤ chance (fun A => A+T=univ) k := by
  obtain ⟨T,tc,law⟩ := Green39QuotientHitLaw.cyclic (m:=m) bp
  refine ⟨T,tc,?_⟩
  intro k fit p q D pp qp norm dp shift
  have first := lower (mono T) (show k≤Fintype.card (ZMod (b*m)) by rwa [ZMod.card]) pp qp norm dp
    (show (Fintype.card (ZMod (b*m)):ℝ)*p+D≤k by rwa [ZMod.card])
  have eq := law p q norm
  simp only [eq_univ_iff_forall,Finset.mem_add] at first eq ⊢
  rw [eq,ZMod.card] at first
  linarith only [first]

#print axioms upper_estimate
#print axioms subgroup_estimate

end Green39SecondOrderTemplates
