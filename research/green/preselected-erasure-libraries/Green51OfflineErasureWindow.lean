import Green51ShearInsuranceLoad
import Green51AdversarialShearPrefix
import Green51PreselectedShearDimension

/-! # Sparse cubic samples admit preselected libraries robust to sublinear erasure -/

open scoped Pointwise

open Finset Filter Green51FibreBalance Green51SparseOrbitCounts Green51PowerOrbitOptima
open Green51AdaptiveShearRepair Green51BalancedOmissions Green51SparseCoverTime Green51LabelledCoverPaths
open Green51CubicStoppingTimes Green51ShearLibraries Green51FixedErasureRedundancy
open scoped Classical Topology

namespace Green51ShearLibraryInsurance

variable {K : ℕ → Type*} [∀ i,Field (K i)] [∀ i,Fintype (K i)] [∀ i,CharP (K i) 2] [∀ i,Algebra F (K i)]

theorem robust_mean_le {E : Type*} [Field E] [Fintype E] [CharP E 2] [Algebra F E] {n a : ℕ}
    (B : Fin a → E) (d m e : ℕ) (z : (Fin n → Eˣ×E) → Fin n → E) :
    event_mean (fun v => robust B d m e (z v) v) ≤
      event_mean (fun v => physicalLibrary (library (survivingPrefix B d)) m e (z v) v) := by
  classical
  apply finite_mean_mono
  intro v
  by_cases h : robust B d m e (z v) v
  · simp [h,survives_prefix h]
  · simp only [h,if_false]
    split_ifs <;> norm_num

theorem offline_erasure_window (m e : ℕ → ℕ) (go : Tendsto m atTop atTop) (hm : ∀ i,2 ≤ m i)
    (dim : ∀ i,Fintype.card (K i)=2^m i)
    (thin : Tendsto (fun i => ((orbit (K i) (2^(e i+m i)-3)).card:ℝ)/Fintype.card (K i)) atTop (𝓝 0)) :
    ∃ n : ℕ → ℕ,(∀ i,n i ≤ 2*m i) ∧
      let μ := fun i => loadAt (K i) (m i) (e i) (n i)
      Tendsto μ atTop atTop ∧
      (∀ d : ℕ → ℕ,Tendsto (fun i => (d i:ℝ)/μ i) atTop (𝓝 0) →
        ∃ (t : ℕ → ℕ) (B : (i : ℕ) → Fin (t i) → K i),Tendsto (fun i => (t i:ℝ)/μ i) atTop (𝓝 1) ∧
          ∀ z : (i : ℕ) → (Fin (n i) → (K i)ˣ×K i) → Fin (n i) → K i,
            Tendsto (fun i => event_mean (fun v => ¬robust (B i) (d i) (m i) (e i) (z i v) v)) atTop (𝓝 0)) ∧
      (∀ (δ : ℝ),0<δ → ∀ (t d : ℕ → ℕ),(∀ᶠ i in atTop,((t i-d i:ℕ):ℝ) ≤ (1-δ)*μ i) →
        ∀ (B : (i : ℕ) → Fin (t i) → K i) (z : (i : ℕ) → (Fin (n i) → (K i)ˣ×K i) → Fin (n i) → K i),
          Tendsto (fun i => event_mean (fun v => robust (B i) (d i) (m i) (e i) (z i v) v)) atTop (𝓝 0)) ∧
      (∀ (z : (i : ℕ) → ℕ → K i) (extra : ℕ),
        Tendsto (fun i => prefixChance (z i) (e i) (n i+extra)) atTop (𝓝 0)) := by
  classical
  obtain ⟨n,hn,up,⟨s,B,rate,success⟩,fail,blind⟩ := sparse_budget m e go hm dim thin
  refine ⟨n,hn,up,?_,?_,blind⟩
  · intro d sub
    choose C insured using fun i => blind_transform (d i) (B i)
    refine ⟨fun i => width (s i) (d i),C,load_rates up rate sub,?_⟩
    intro z
    simpa only [insured] using success z
  · intro δ pos t d cap B z
    exact squeeze_zero (fun i => (event_unit _).1) (fun i => robust_mean_le (B i) (d i) (m i) (e i) (z i))
      (fail δ pos (fun i => t i-d i) cap (fun i => survivingPrefix (B i) (d i)) z)

end Green51ShearLibraryInsurance

#print axioms Green51ShearLibraryInsurance.robust_mean_le
#print axioms Green51ShearLibraryInsurance.offline_erasure_window
