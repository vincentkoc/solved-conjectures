import Green51SharpErasureRedundancy

/-! # Optimal redundancy for erased cubic shears in every finite field -/

open scoped Pointwise

open Filter Real Green51FibreBalance Green51ShearErasureCodes Green51ShortErasureBudgets
open scoped Classical Topology

namespace Green51FixedErasureRedundancy

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

noncomputable def physicalWidth {l : ℕ} (m e d : ℕ) (z : Fin l → K) (v : Fin l → Kˣ×K) : ℕ :=
  sInf {n | realizes m e n d z v}

theorem minimum_attained {m l : ℕ} (hm : 2 ≤ m) (dim : Fintype.card K=2^m)
    (e d : ℕ) (z : Fin l → K) (v : Fin l → Kˣ×K) :
    let S := survivorLabels m e v
    LinearIndependent F (fun j : S => j.val.1) →
      physicalWidth m e d z v=width S.card d ∧ realizes m e (width S.card d) d z v := by
  dsimp only
  intro ind
  have good := (field_feasible hm dim e (width (survivorLabels m e v).card d) d z v).mpr ⟨ind,width_feasible _ _⟩
  refine ⟨?_,good⟩
  unfold physicalWidth width
  congr 1
  ext n
  exact (field_feasible hm dim e n d z v).trans (and_iff_right ind)

theorem original_redundancy (r : ℕ) : ∃ S₀ : ℕ,∀ (K : Type*) [Field K] [Fintype K]
    [CharP K 2] [Algebra F K] {m l : ℕ},2 ≤ m → Fintype.card K=2^m →
    ∀ (e : ℕ) (z : Fin l → K) (v : Fin l → Kˣ×K),
      let S := survivorLabels m e v
      S₀ ≤ S.card → LinearIndependent F (fun j : S => j.val.1) →
      let n := physicalWidth m e (2*r) z v
      realizes m e n (2*r) z v ∧ physicalWidth m e (2*r+1) z v=n+1 ∧
        (r:ℝ)*logb 2 S.card-logb 2 r.factorial≤(n:ℝ)-S.card ∧
        (n:ℝ)-S.card ≤ (r:ℝ)*logb 2 S.card+2*r := by
  obtain ⟨N,all⟩ := eventually_atTop.mp (fixed_redundancy r)
  refine ⟨N+1,?_⟩
  intro E _ _ _ _ m l hm hdim e z v
  dsimp only
  intro large ind
  let S := survivorLabels m e v
  have p : 0<S.card := by change N+1≤S.card at large;omega
  have even := minimum_attained hm hdim e (2*r) z v ind
  have odd := minimum_attained hm hdim e (2*r+1) z v ind
  rw [even.1,odd.1]
  exact ⟨even.2,odd_width p r,all S.card (by change N+1≤S.card at large;omega)⟩

end Green51FixedErasureRedundancy

#print axioms Green51FixedErasureRedundancy.physicalWidth
#print axioms Green51FixedErasureRedundancy.minimum_attained
#print axioms Green51FixedErasureRedundancy.original_redundancy
