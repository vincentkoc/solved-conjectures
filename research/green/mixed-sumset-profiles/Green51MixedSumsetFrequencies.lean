import Green51SimultaneousIncidenceLaws
import Green51CrossSumIncidences

/-! # Full multiplicity laws for a prescribed menu of mixed sumsets in finite groups -/

open scoped Pointwise

open Finset Filter Topology Real Green51SlicePoissonHistogram
namespace Green51CrossSumProfiles
open scoped Classical Pointwise

noncomputable def mixed_distance {G : Type*} [AddGroup G] [DecidableEq G] [Fintype G] (B A : Finset G) (lam : ℝ) :=
  histogram_distance univ (translate_row A) B lam

noncomputable def mixed_failures {G : Type*} [AddGroup G] [DecidableEq G] [Fintype G]
    (D : Finset (Finset G)) (b : ℕ) (lam ε : ℝ) :=
  (univ.powersetCard b).filter fun B => ∃ A∈D,ε≤ mixed_distance B A lam

theorem exponential_menu {G : ℕ→Type*} [∀ k,AddGroup (G k)] [∀ k,DecidableEq (G k)] [∀ k,Fintype (G k)]
    (D : ∀ k,Finset (Finset (G k))) (a b : ℕ→ℕ) {lam ε : ℝ} (hl : 0≤lam) (ep : 0<ε)
    (gn : Tendsto (fun k => Fintype.card (G k)) atTop atTop) (ga : Tendsto a atTop atTop) (gb : Tendsto b atTop atTop)
    (room : ∀ᶠ k in atTop,a k≤Fintype.card (G k) ∧ b k≤Fintype.card (G k))
    (size : ∀ᶠ k in atTop,∀ A∈D k,A.card=a k)
    (mass : Tendsto (fun k => (a k:ℝ)*b k/Fintype.card (G k)) atTop (𝓝 lam)) :
    ∃ C γ : ℝ,0<C ∧ 0<γ ∧ ∀ᶠ k in atTop,
      ((mixed_failures (D k) (b k) lam ε).card:ℝ)/((Fintype.card (G k)).choose (b k):ℝ)≤
        (D k).card*C*exp (-γ*b k) := by
  classical
  let E (k : ℕ) := (univ : Finset (G k))
  have ok : ∀ᶠ k in atTop,a k≤(E k).card ∧ b k≤(E k).card ∧ (E k).Nonempty := by
    simpa [E] using room
  have cap : ∀ᶠ k in atTop,(b k:ℝ)*a k≤(lam+1)*(E k).card := by
    filter_upwards [mass.eventually_lt_const (show lam<lam+1 by linarith)] with k h
    have pos : (0:ℝ)<Fintype.card (G k) := by exact_mod_cast Fintype.card_pos
    simpa [E,mul_comm] using ((div_lt_iff₀ pos).mp h).le
  have data : ∀ᶠ k in atTop,∀ A∈D k,(∀ y∈E k,translate_row A y⊆E k ∧ (translate_row A y).card=a k) ∧
      ∀ x∈E k,(column (E k) (translate_row A) x).card≤a k := by
    filter_upwards [size] with k shape
    intro A ha
    refine ⟨fun y _ => ⟨subset_univ _,(translate_size A y).trans (shape A ha)⟩,?_⟩
    intro x _
    change (column univ (translate_row A) x).card≤_
    rw [translate_column]
    exact card_image_le.trans_eq (shape A ha)
  have h := menu_rate E E D (fun _ => translate_row) a b a hl ep (show 0≤lam+1 by linarith)
    (by simpa [E] using gn) ga gb ok (by simpa [E] using mass) cap data
  obtain ⟨C,γ,cp,gp,rate⟩ := h
  refine ⟨C,γ,cp,gp,?_⟩
  filter_upwards [rate] with k hk
  have eq : mixed_failures (D k) (b k) lam ε=menu_failures (E k) (E k) (D k) translate_row (b k) lam ε := by
    apply Finset.Subset.antisymm
    · intro B hB
      obtain ⟨hb,A,ha,h⟩ := mem_filter.mp hB
      exact mem_biUnion.mpr ⟨A,ha,mem_filter.mpr ⟨hb,h⟩⟩
    · intro B hB
      obtain ⟨A,ha,h⟩ := mem_biUnion.mp hB
      obtain ⟨hb,bad⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨hb,A,ha,bad⟩
  simpa [eq,E] using hk

theorem original {G : ℕ→Type*} [∀ k,AddGroup (G k)] [∀ k,DecidableEq (G k)] [∀ k,Fintype (G k)]
    (D : ∀ k,Finset (Finset (G k))) (a b : ℕ→ℕ) {lam ε : ℝ} (hl : 0≤lam) (ep : 0<ε)
    (gn : Tendsto (fun k => Fintype.card (G k)) atTop atTop) (ga : Tendsto a atTop atTop) (gb : Tendsto b atTop atTop)
    (room : ∀ᶠ k in atTop,a k≤Fintype.card (G k) ∧ b k≤Fintype.card (G k))
    (size : ∀ᶠ k in atTop,∀ A∈D k,A.card=a k)
    (mass : Tendsto (fun k => (a k:ℝ)*b k/Fintype.card (G k)) atTop (𝓝 lam))
    (entropy : Tendsto (fun k => log (((D k).card:ℝ)+1)/b k) atTop (𝓝 0)) :
    Tendsto (fun k => ((mixed_failures (D k) (b k) lam ε).card:ℝ)/((Fintype.card (G k)).choose (b k):ℝ)) atTop (𝓝 0) :=
  menu_limit b _ gb entropy _ (fun _ => by positivity) (exponential_menu D a b hl ep gn ga gb room size mass)

theorem atom_error {V W : Type*} [DecidableEq V] (Y : Finset W) (H : W→Finset V) (B : Finset V) {lam : ℝ}
    (hl : 0≤lam) (j : ℕ) : |fraction Y H B j-poisson_mass lam j|≤2*histogram_distance Y H B lam := by
  let f (i : ℕ) := |fraction Y H B i-poisson_mass lam i|
  have h : Summable f := by
    apply summable_of_sum_le (c:=2) (fun _ => abs_nonneg _)
    intro J
    calc ∑ i∈J,f i ≤ ∑ i∈J,(fraction Y H B i+poisson_mass lam i) := by
           apply sum_le_sum
           intro i _
           have p : 0≤fraction Y H B i := by unfold fraction statistic;positivity
           have q : 0≤poisson_mass lam i := by unfold poisson_mass;positivity
           dsimp [f];rw [abs_le];constructor <;> linarith
         _ ≤ _ := by rw [sum_add_distrib];linarith only [frequency_cap Y H B J,poisson_cap hl J]
  have le := h.le_tsum j (fun i _ => abs_nonneg _)
  unfold histogram_distance
  change f j≤2*((∑' i,f i)/2)
  linarith

theorem sumset_error {G : Type*} [AddGroup G] [DecidableEq G] [Fintype G] (B A : Finset G) {lam : ℝ} (hl : 0≤lam) :
    |((B+A).card:ℝ)/Fintype.card G-(1-exp (-lam))|≤2*mixed_distance B A lam := by
  have h := atom_error univ (translate_row A) B hl 0
  rw [sumset_fraction] at h
  simp only [poisson_mass,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,one_mul] at h
  rw [show ((B+A).card:ℝ)/Fintype.card G-(1-exp (-lam))= -(1-((B+A).card:ℝ)/Fintype.card G-exp (-lam)) by ring,abs_neg]
  exact h

end Green51CrossSumProfiles

#print axioms Green51CrossSumProfiles.mixed_distance
#print axioms Green51CrossSumProfiles.mixed_failures
#print axioms Green51CrossSumProfiles.exponential_menu
#print axioms Green51CrossSumProfiles.original
#print axioms Green51CrossSumProfiles.atom_error
#print axioms Green51CrossSumProfiles.sumset_error
