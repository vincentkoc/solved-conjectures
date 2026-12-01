import Green51ClosedCubicRankSpectrum

/-! # compactness of the rank-weighted word distributions -/

open scoped Pointwise

open Filter Set Green51FibreBalance
open scoped Topology

namespace Green51TripleCubicSpectra

theorem subsequence (a b c : ℕ → ℕ) (tri : ∀ n,Triangle (a n) (b n) (c n)) :
    ∃ P,Admissible P ∧ ∃ φ : ℕ → ℕ,StrictMono φ ∧
      ∀ w : Fin 3 → F,Tendsto (fun n => law (a (φ n)) (b (φ n)) (c (φ n)) w) atTop (𝓝 (P w)) := by
  let s := Weights ×ˢ (Weights ×ˢ Weights)
  let vector := fun n => (weight (a n),weight (b n),weight (c n))
  have wc : IsCompact Weights := decay.isCompact_insert_range
  have compact : IsCompact s := wc.prod (wc.prod wc)
  have mem (n : ℕ) : vector n∈s :=
    ⟨Or.inr ⟨a n,rfl⟩,Or.inr ⟨b n,rfl⟩,Or.inr ⟨c n,rfl⟩⟩
  obtain ⟨⟨x,y,z⟩,_,φ,strict,h⟩ := compact.tendsto_subseq mem
  have hx : Tendsto (fun n => weight (a (φ n))) atTop (𝓝 x) := (continuous_fst.tendsto (x,y,z)).comp h
  have hy : Tendsto (fun n => weight (b (φ n))) atTop (𝓝 y) := ((continuous_fst.comp continuous_snd).tendsto (x,y,z)).comp h
  have hz : Tendsto (fun n => weight (c (φ n))) atTop (𝓝 z) := ((continuous_snd.comp continuous_snd).tendsto (x,y,z)).comp h
  have lim := mix_limit (a ∘ φ) (b ∘ φ) (c ∘ φ) hx hy hz
  exact ⟨mix x y z,necessary (a ∘ φ) (b ∘ φ) (c ∘ φ) _ (fun n => tri (φ n)) lim,φ,strict,lim⟩

end Green51TripleCubicSpectra

#print axioms Green51TripleCubicSpectra.subsequence
