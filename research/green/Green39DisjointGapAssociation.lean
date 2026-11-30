import Green39OppositeWeightMeans

/-! # Disjoint coordinate events for uniform weak compositions -/

open Finset Green39CompositionPolyaStep Green39CompositionBlockSplit
open scoped Classical

namespace Green39DisjointGapAssociation

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

noncomputable abbrev rename (e : I ≃ J) := (Finsupp.domCongr e : (I →₀ ℕ) ≃+ (J →₀ ℕ))

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem at_rename (e : I ≃ J) (f : I →₀ ℕ) (j : J) : rename e f j = f (e.symm j) := by
  rfl

theorem sum_rename (e : I ≃ J) (n : ℕ) (v : (J →₀ ℕ) → ℝ) :
    (∑ f ∈ layer I n, v (rename e f)) = ∑ g ∈ layer J n, v g := by
  apply sum_equiv (rename e).toEquiv
  · intro f
    rw [mass,mass]
    have h := e.symm.sum_comp (fun i => f i)
    exact (congrArg (· = n) h.symm).to_iff
  · intros
    rfl

theorem card_rename (e : I ≃ J) (n : ℕ) :
    ((layer I n).card : ℝ) = (layer J n).card := by
  simpa using sum_rename e n (fun _ => (1:ℝ))

def depends (S : Finset I) (w : (I →₀ ℕ) → ℝ) :=
  ∀ x y, (∀ i ∈ S, x i = y i) → w x = w y

/-- Positive events on two disjoint coordinate sets have nonpositive covariance. -/
theorem pair (n : ℕ) (S T : Finset I) (dis : Disjoint S T)
    (hs : S.Nonempty) (ht : T.Nonempty) (w v : (I →₀ ℕ) → ℝ)
    (ws : depends S w) (vt : depends T v) (hw : Monotone w) (hv : Monotone v) :
    ((layer I n).card : ℝ)*(∑ f ∈ layer I n,w f * v f) ≤
      (∑ f ∈ layer I n,w f)*(∑ f ∈ layer I n,v f) := by
  classical
  let L := {i : I // i∈S}
  let R := {i : I // i∉S}
  have : Nonempty L := hs.to_subtype
  obtain ⟨j,hj⟩ := ht
  have : Nonempty R := ⟨⟨j,fun h => disjoint_left.mp dis h hj⟩⟩
  let e : L⊕R ≃ I := Equiv.sumCompl (·∈S)
  let W := fun x : L →₀ ℕ => w (rename e (x.sumElim (0 : R →₀ ℕ)))
  let V := fun y : R →₀ ℕ => v (rename e ((0 : L →₀ ℕ).sumElim y))
  have Wi : Monotone W := by
    intro x y h
    apply hw
    intro i
    simp only [at_rename]
    cases e.symm i with
    | inl l => exact h l
    | inr r => exact le_rfl
  have Vi : Monotone V := by
    intro x y h
    apply hv
    intro i
    simp only [at_rename]
    cases e.symm i with
    | inl l => exact le_rfl
    | inr r => exact h r
  have left (f : L⊕R →₀ ℕ) : W (split f).1 = w (rename e f) := by
    apply ws
    intro i hi
    simp only [at_rename]
    rw [show e.symm i = Sum.inl (⟨i,hi⟩ : L) from e.symm_apply_eq.mpr rfl]
    rfl
  have right (f : L⊕R →₀ ℕ) : V (split f).2 = v (rename e f) := by
    apply vt
    intro i hi
    have h : i∉S := fun h => disjoint_left.mp dis h hi
    simp only [at_rename]
    rw [show e.symm i = Sum.inr (⟨i,h⟩ : R) from e.symm_apply_eq.mpr rfl]
    rfl
  have bound := Green39OppositeWeightMeans.negative n W V Wi Vi
  simp_rw [left,right] at bound
  rw [card_rename e n, sum_rename e n (fun f => w f * v f),sum_rename,sum_rename] at bound
  exact bound

/-- Two decreasing coordinate tests on disjoint supports also have nonpositive covariance. -/
theorem decreasing [Nonempty I] (n : ℕ) (S T : Finset I) (dis : Disjoint S T)
    (hs : S.Nonempty) (ht : T.Nonempty) (w v : (I →₀ ℕ) → ℝ)
    (ws : depends S w) (vt : depends T v) (hw : Antitone w) (hv : Antitone v) :
    mean n (fun f => w f * v f) ≤ mean n w * mean n v := by
  have q := pair n S T dis hs ht (fun f => - w f) (fun f => - v f)
    (fun x y eq => congrArg Neg.neg (ws x y eq)) (fun x y eq => congrArg Neg.neg (vt x y eq))
    (fun _ _ le => neg_le_neg (hw le)) (fun _ _ le => neg_le_neg (hv le))
  simp only [neg_mul_neg, sum_neg_distrib] at q
  have hc : (0:ℝ) < (layer I n).card := by exact_mod_cast pos (I:=I) n
  apply (mul_le_mul_iff_right₀ hc).mp
  apply (mul_le_mul_iff_right₀ hc).mp
  calc
    _ = (layer I n).card*(∑ f ∈ layer I n,w f * v f) := by
      rw [Green39OppositeWeightMeans.scaled]
    _ ≤ _ := q
    _ = ((layer I n).card:ℝ)*((layer I n).card*(mean n w * mean n v)) := by
      rw [←Green39OppositeWeightMeans.scaled n w,←Green39OppositeWeightMeans.scaled n v]
      ring

/-- Product domination for decreasing nonnegative weights on disjoint nonempty blocks. -/
theorem product_bound [Nonempty I] {K : Type*} [DecidableEq K] (n : ℕ)
    (U : Finset K) (D : K → Finset I) (w : K → (I →₀ ℕ) → ℝ)
    (hd : ∀ i, (D i).Nonempty) (hw : ∀ i, depends (D i) (w i))
    (ha : ∀ i, Antitone (w i)) (hn : ∀ i f, 0 ≤ w i f)
    (sep : ∀ i ∈ U, ∀ j ∈ U, i≠j → Disjoint (D i) (D j)) :
    mean n (fun f => ∏ i ∈ U,w i f) ≤ ∏ i ∈ U, mean n (w i) := by
  classical
  induction U using Finset.induction_on with
  | empty => simp [Green39OppositeWeightMeans.constant]
  | @insert a s h ih =>
    by_cases empty : s = ∅
    · subst s
      simp
    have sn := Finset.nonempty_iff_ne_empty.mpr empty
    let F := fun f => ∏ i ∈ s, w i f
    have inc : Antitone F := fun _ _ le => prod_le_prod (fun i _ => hn i _) (fun i _ => ha i le)
    have supp : depends (s.biUnion D) F := by
      intro x y eq
      apply prod_congr rfl
      intro i hi
      exact hw i x y (fun j hj => eq j (mem_biUnion.mpr ⟨i,hi,hj⟩))
    have dis : Disjoint (D a) (s.biUnion D) := (disjoint_biUnion_right ..).mpr fun i hi =>
      sep a (mem_insert_self ..) i (mem_insert_of_mem hi) (ne_of_mem_of_not_mem hi h).symm
    have bound := decreasing n _ _ dis (hd a) (sn.biUnion fun i _ => hd i)
      (w a) F (hw a) supp (ha a) inc
    have rem := ih (fun i hi j hj eq => sep i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) eq)
    have nz : 0 ≤ mean n (w a) := div_nonneg (sum_nonneg fun i _ => hn a i) (Nat.cast_nonneg _)
    simpa only [prod_insert h] using bound.trans (mul_le_mul_of_nonneg_left rem nz)

#print axioms decreasing
#print axioms product_bound

#print axioms sum_rename
#print axioms pair

end Green39DisjointGapAssociation
