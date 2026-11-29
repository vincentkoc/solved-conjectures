import ThetaPrefixDigitCells

/-! Finite words of even-CF digits give disjoint cylinders of known total Lebesgue length. -/
noncomputable section
open Set Finset MeasureTheory
namespace Arxiv.«2501.03234».ThetaPrefixWordMass
open ThetaPrefixDigitCells ThetaPrefixCellIntegral ThetaPrefixAlphabetLoss ThetaPrefixCutoffJacobian
open ThetaPrefixNeutralBranch ThetaPrefixInterlacing

def Word (K : ℕ) : ℕ → Type
  | 0 => Unit
  | t+1 => Word K t × Digit K

instance wordFinite (K : ℕ) (t : ℕ) : Fintype (Word K t) := by
  induction t with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ t ih => exact @instFintypeProd _ _ ih inferInstance

theorem count (K t : ℕ) : Fintype.card (Word K t) = (2*K)^t := by
  induction t with
  | zero => rw [pow_zero]; exact @Fintype.card_unique Unit _ _
  | succ t ih =>
    change Fintype.card (Word K t × (Fin K × Bool)) = _
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,ih,pow_succ]
    ring

def cell {K : ℕ} : {t : ℕ} → Word K t → Cell
  | 0, _ => whole
  | _+1, w => branch w.2 (cell w.1)

theorem unique_word {K t : ℕ} {w v : Word K t} {x : ℝ}
    (hw : x ∈ (cell w).inside) (hv : x ∈ (cell v).inside) : w = v := by
  induction t generalizing x with
  | zero => exact @Subsingleton.elim Unit _ w v
  | succ t ih =>
    rcases w with ⟨w,d⟩
    rcases v with ⟨v,e⟩
    obtain ⟨a,ha,rfl⟩ := (represents _ _).mp hw
    obtain ⟨b,hb,he⟩ := (represents _ _).mp hv
    obtain ⟨rfl,rfl⟩ := unique_branch (Cell.unit hb) (Cell.unit ha) he
    exact Prod.ext (ih ha hb) rfl

def mass (f : ℝ → ℝ) (I : Cell) : ℝ := ∫ x in I.lo..I.hi, f x

lemma single_level (K : ℕ) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) (I : Cell) :
    (∑ d : Digit K, mass f (branch d I)) = mass (transfer K f) I := by
  have ha : I.lo ∈ Set.Icc (0 : ℝ) 1 := ⟨I.bottom,I.ordered.le.trans I.top⟩
  have hb : I.hi ∈ Set.Icc (0 : ℝ) 1 := ⟨I.bottom.trans I.ordered.le,I.top⟩
  change (∑ d : Fin K × Bool, _) = _
  rw [Fintype.sum_prod_type]
  unfold mass transfer
  rw [intervalIntegral.integral_finsetSum (f := fun i x => left f i x + right f i x) (fun i _ => inner ((left_cont hf i).add (right_cont hf i)) ha hb)]
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_add (inner (left_cont hf i.val) ha hb) (inner (right_cont hf i.val) ha hb),
    integral_inc f i.val I.bottom I.ordered.le I.top,integral_dec f i.val I.bottom I.ordered.le I.top]
  simp [Fintype.sum_bool,branch]

private theorem transfer_cont (K : ℕ) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    ContinuousOn (transfer K f) (Set.Icc 0 1) :=
  continuousOn_finsetSum _ fun i _ => (left_cont hf i).add (right_cont hf i)

lemma weighted (K t : ℕ) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    (∑ w : Word K t, mass f (cell w)) = mass ((transfer K)^[t] f) whole := by
  induction t generalizing f with
  | zero => change (∑ _ : Unit, mass f whole) = _; simp
  | succ t ih =>
    change (∑ w : Word K t × Digit K, mass f (branch w.2 (cell w.1))) = _
    rw [Fintype.sum_prod_type]
    simp only [single_level K hf]
    rw [ih (transfer_cont K hf), Function.iterate_succ_apply]

theorem total_length (K t : ℕ) :
    (∑ w : Word K t, ((cell w).hi-(cell w).lo)) = ∫ x in (0 : ℝ)..1, jacobian K t x := by
  have he (n : ℕ) : (transfer K)^[n] (fun _ => (1 : ℝ)) = jacobian K n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,jacobian]
  simpa [mass,whole,he] using weighted K t (f := fun _ => (1 : ℝ)) continuousOn_const

#print axioms unique_word
#print axioms total_length

end Arxiv.«2501.03234».ThetaPrefixWordMass
