import Green51TripleCubicRankMetric

/-! # direct sums and transports of binary rank triples -/

open scoped Pointwise

open Green51FibreBalance

namespace Green51TripleCubicSpectra

variable {V W : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]

def Fits (V : Type*) [AddCommGroup V] [Module F V] (a b c : ℕ) : Prop :=
  ∃ f g : V →ₗ[F] V,rankOf f=a ∧ rankOf g=b ∧ rankOf (f+g)=c

noncomputable def transport (e : V ≃ₗ[F] W) (f : V →ₗ[F] V) : W →ₗ[F] W :=
  (e.toLinearMap.comp f).comp e.symm.toLinearMap

theorem transport_rank (e : V ≃ₗ[F] W) (f : V →ₗ[F] V) : rankOf (transport e f)=rankOf f := by
  unfold rankOf transport
  rw [LinearEquiv.range_comp,LinearMap.range_comp,e.finrank_map_eq]

theorem transfer (e : V ≃ₗ[F] W) {a b c : ℕ} (h : Fits V a b c) : Fits W a b c := by
  obtain ⟨f,g,ha,hb,hc⟩ := h
  refine ⟨transport e f,transport e g,(transport_rank e f).trans ha,(transport_rank e g).trans hb,?_⟩
  have add : transport e f+transport e g=transport e (f+g) := by
    ext x
    exact (e.map_add _ _).symm
  rw [add,transport_rank,hc]

theorem combine {a b c a' b' c' : ℕ} (h : Fits V a b c) (h' : Fits W a' b' c') :
    Fits (V×W) (a+a') (b+b') (c+c') := by
  obtain ⟨f,g,ha,hb,hc⟩ := h
  obtain ⟨f',g',ha',hb',hc'⟩ := h'
  refine ⟨f.prodMap f',g.prodMap g',?_,?_,?_⟩
  · rw [rank_prod,ha,ha']
  · rw [rank_prod,hb,hb']
  · rw [←LinearMap.prodMap_add,rank_prod,hc,hc']

end Green51TripleCubicSpectra

#print axioms Green51TripleCubicSpectra.transport_rank
#print axioms Green51TripleCubicSpectra.transfer
#print axioms Green51TripleCubicSpectra.combine
