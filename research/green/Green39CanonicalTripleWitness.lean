import Green39UnrestrictedTripleGrowth
import Green39UnrestrictedDoubling
import Green39PrimeAffineThreshold

/-! # The source probability after imposing necessary growth on its witnesses -/

open Filter Topology Finset Real Green39IndependentSliceProbability Green39UnrestrictedCoverBound
open Green39UnrestrictedTripleGrowth Green39UnrestrictedDoubling Green39PrimeAffineThreshold
open Green39SharpAffineHoles Green39TypicalDifferenceSet Green39AdaptiveAffineHoles
open scoped Classical Pointwise

namespace Green39CanonicalTripleWitness

def witness {G : Type*} [Fintype G] [AddCommGroup G] (β : ℝ) (C k : ℕ) (A : Finset G) : Prop :=
  ∃ T : Finset G, T.card≤C*k ∧ A+T=univ ∧ β*k*log k < ((T+T)-T).card ∧
    β*log k < (C:ℝ)*((T+T).card/(T.card:ℝ))^3

def ordinary {G : Type*} [Fintype G] [AddCommGroup G] (c : ℕ) (A : Finset G) : Prop :=
  ∃ T : Finset G, T.card ≤ c ∧ A+T=univ

private theorem compare {G : Type*} [Fintype G] [AddCommGroup G] {C k : ℕ} (kp : 0<k) (β : ℝ) :
    0 ≤ chance (ordinary (G:=G) (C*k)) k - chance (witness (G:=G) β C k) k ∧
    chance (ordinary (G:=G) (C*k)) k - chance (witness (G:=G) β C k) k ≤
      chance (smallTripleCover (G:=G) ⌊β*k*log k⌋₊) k := by
  let P := ordinary (G:=G) (C*k)
  let Q := witness (G:=G) β C k
  let R := smallTripleCover (G:=G) ⌊β*k*log k⌋₊
  have incl : chance Q k ≤ chance P k := chance_mono k (by
    rintro A ⟨T,sz,cover,_⟩;exact ⟨T,sz,cover⟩)
  refine ⟨sub_nonneg.mpr incl,?_⟩
  have sub : chance P k ≤ chance (fun A => Q A ∨ R A) k := chance_mono k (by
    rintro A ⟨T,sz,cov⟩
    by_cases small : R A
    · exact Or.inr small
    apply Or.inl
    have big : ⌊β*k*log k⌋₊ < ((T+T)-T).card := by
      by_contra! h;exact small ⟨T,cov,h⟩
    refine ⟨T,sz,cov,Nat.lt_of_floor_lt big,?_⟩
    have cert := doubling_for_cover (C:=(C:ℝ)) A T cov small (by exact_mod_cast sz)
    have kk : (0:ℝ)<k := by exact_mod_cast kp
    apply (mul_lt_mul_iff_left₀ kk).mp
    nlinarith only [cert])
  have h := sub.trans (chance_or k Q R)
  change chance P k - chance Q k ≤ chance R k
  linarith only [h]

theorem source_gap {p C k : ℕ} [NeZero p] (kp : 0<k) (fit : k≤p) (β : ℝ) :
    0 ≤ (Green39.proportionCoverable p k (C*k):ℝ) - chance (witness (G:=ZMod p) β C k) k ∧
    (Green39.proportionCoverable p k (C*k):ℝ) - chance (witness (G:=ZMod p) β C k) k ≤
      chance (smallTripleCover (G:=ZMod p) ⌊β*k*log k⌋₊) k := by
  rw [source_proportion fit]
  have eq : (fun A : Finset (ZMod p) => ∃ T : Finset (ZMod p), T.card≤C*k ∧ A+T=univ) =
      ordinary (G:=ZMod p) (C*k) := by
    funext A
    simp only [ordinary,Finset.eq_univ_iff_forall,Finset.mem_add]
  rw [eq]
  exact compare kp β

noncomputable def restricted (β : ℝ) (p : Prime) : ℝ :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  chance (witness (G:=ZMod p.val) β 100 p.val.sqrt) p.val.sqrt

theorem gap_tends_to_zero {β : ℝ} (bp : 0<β) (bq : β<1/4) :
    Tendsto (fun p : Prime => (Green39.proportionCoverable p.val p.val.sqrt (100*p.val.sqrt):ℝ)
      - restricted β p) atTop (𝓝 0) := by
  have top := sqrt_top.comp prime_order_top
  have inv : Tendsto (fun k : ℕ => 1/(k:ℝ)) atTop (𝓝 0) := by
    simpa only [one_div,Pi.inv_def] using (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop
  apply squeeze_zero' _ _ (inv.comp top)
  · filter_upwards with p
    let _ : Fact p.val.Prime := ⟨p.property⟩
    exact (source_gap (C:=100) (Nat.sqrt_pos.mpr p.property.pos) (Nat.sqrt_le_self _) β).1
  · filter_upwards [top.eventually (lower_rate bp bq)] with p rate
    let _ : Fact p.val.Prime := ⟨p.property⟩
    exact (source_gap (C:=100) (Nat.sqrt_pos.mpr p.property.pos) (Nat.sqrt_le_self _) β).2.trans
      (rate (ZMod p.val) (by simp))

theorem green39_iff {β : ℝ} (bp : 0<β) (bq : β<1/4) :
    (Tendsto (fun p : Prime => (Green39.proportionCoverable p.val p.val.sqrt (100*p.val.sqrt):ℝ))
      atTop (𝓝 1)) ↔ Tendsto (restricted β) atTop (𝓝 1) := by
  have gap := gap_tends_to_zero bp bq
  constructor
  · intro h
    have h' := h.sub gap
    simpa only [sub_zero,Pi.sub_apply,sub_sub_cancel] using h'
  · intro h
    have h' := gap.add h
    simpa only [zero_add,Pi.add_apply,sub_add_cancel] using h'

#print axioms source_gap
#print axioms gap_tends_to_zero
#print axioms green39_iff

end Green39CanonicalTripleWitness
