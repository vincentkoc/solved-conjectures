import Green33IntervalRoundedCells
import Green33IntervalSignatureCount
import Green33StrictReduction
import FormalConjectures.GreensOpenProblems.«33»

/-! One signature records each arm's side of the cut at every allowed length. -/
open Finset
namespace Green33IntervalBlocks
variable {N t : ℕ} [NeZero N] {ι : Type*} [DecidableEq ι]

/-- A pair of arms is tested on an arbitrary translate at any of t lengths. -/
def atSomeLength (A : Finset (ZMod N)) (label : ZMod N→ι) (L : Fin t→ℕ) (i j : ι) : Prop :=
  ∃ s,intervalRelation A label 1 (L s) i j

private theorem single_separator (A : Finset (ZMod N)) (label : ZMod N→ι) {L : ℕ}
    (hk : 2≤L) (ok : (2*L)∣N ∨ 20000*L≤N) :
    ∃ c : ι→Prop,∀ i j,intervalRelation A label 1 L i j → (c i ↔ ¬c j) := by
  rcases ok with dvd|large
  · let : NeZero (2*L) := ⟨by omega⟩
    let q := ZMod.castHom dvd (ZMod (2*L))
    refine ⟨fun i => 3/4<‖moment (arm A label i) (phase q.toAddMonoidHom) 1‖,?_⟩
    rintro i j ⟨a,eff⟩
    simpa only [not_lt] using rectangle_cut q.toAddMonoidHom a 1 hk q.map_one _ _ eff
  · let χ := roundedPhase N L
    refine ⟨fun i => 3/4<‖moment (arm A label i) χ 1‖,?_⟩
    rintro i j ⟨a,eff⟩
    rw [not_lt]
    obtain ⟨lo,small⟩ := rounded_cell_spectrum hk large a
    have non : (cell a 1 L).Nonempty := by apply card_pos.mp; rw [cyclic_cell_card (by omega)]; omega
    exact rectangle_cut_of_spectrum χ (fun _ => Circle.norm_coe _) (rounded_add N L) _ _ _ non eff lo small

/-- All sums from all pairs qualified at any of t scales count against the
capacity of a complete graph with at most 2^t colour classes. -/
theorem multiscale_bound (A : Finset (ZMod N)) (label : ZMod N→ι) (L : Fin t→ℕ)
    (long : ∀ s,2≤L s) (valid : ∀ s,(2*L s)∣N ∨ 20000*L s≤N) :
    2*2^t*(outputs A label (atSomeLength A label L)).card + A.card^2 ≤ 2^t*A.card^2 := by
  classical
  choose c cut using fun s => single_separator A label (long s) (valid s)
  let code (i : ι) (s : Fin t) := decide (c s i)
  have sep (i j : ι) (edge : atSomeLength A label L i j) : code i≠code j := by
    obtain ⟨s,eff⟩ := edge
    have cross := cut s i j eff
    intro eq
    have same := congrFun eq s
    by_cases hi : c s i
    · have hj := cross.mp hi
      simp [code,hi,hj] at same
    · have hj : c s j := by by_contra h; exact hi (cross.mpr h)
      simp [code,hi,hj] at same
  simpa using palette_bound A label _ code sep

/-- If k² is within B above twice the group order and at most h residues
lack a qualifying representation, then k² ≤ 2^t(B+2h). -/
theorem scale_budget (A : Finset (ZMod N)) (label : ZMod N→ι) (L : Fin t→ℕ)
    (long : ∀ s,2≤L s) (valid : ∀ s,(2*L s)∣N ∨ 20000*L s≤N)
    (B h : ℕ) (size : A.card^2≤2*N+B)
    (miss : N≤(outputs A label (atSomeLength A label L)).card+h) :
    A.card^2 ≤ 2^t*(B+2*h) := by
  let d := 2^t
  let H := (outputs A label (atSomeLength A label L)).card
  have cap : 2*d*H + A.card^2≤d*A.card^2 := multiscale_bound A label L long valid
  have budget := Nat.mul_le_mul_left d size
  have holes := Nat.mul_le_mul_left (2*d) miss
  change N≤H+h at miss
  change 2*d*N≤2*d*(H+h) at holes
  change A.card^2≤d*(B+2*h)
  nlinarith

/-- Under linear budgets, the number of available binary signatures has to
grow at least linearly in k. -/
theorem linear_scale_budget (A : Finset (ZMod N)) (label : ZMod N→ι) (L : Fin t→ℕ)
    (long : ∀ s,2≤L s) (valid : ∀ s,(2*L s)∣N ∨ 20000*L s≤N)
    (C D : ℕ) (non : A.Nonempty) (size : A.card^2≤2*N+C*A.card)
    (miss : N≤(outputs A label (atSomeLength A label L)).card+D*A.card) :
    A.card≤2^t*(C+2*D) := by
  have cap := scale_budget A label L long valid _ _ size miss
  exact Nat.le_of_mul_le_mul_right (by simpa only [pow_two,Nat.mul_assoc,Nat.add_mul] using cap) (card_pos.mpr non)

/-- At one length all certified outputs, including those outside their
certifying intervals, occupy at most k²/4 residues. -/
theorem single_scale_bound (A : Finset (ZMod N)) (label : ZMod N→ι) {L : ℕ} (long : 2≤L)
    (valid : (2*L)∣N ∨ 20000*L≤N) :
    4*(outputs A label (intervalRelation A label 1 L)).card≤A.card^2 := by
  have h := multiscale_bound A label (fun _ : Fin 1 => L) (fun _ => long) (fun _ => valid)
  have eq : atSomeLength A label (fun _ : Fin 1 => L)=intervalRelation A label 1 L := by
    funext i j
    simp [atSomeLength]
  rw [eq] at h
  simp only [pow_one] at h
  omega


end Green33IntervalBlocks

/-! Limiting scope of a bounded menu of interval scales in Green's problem. -/
open Finset Filter
open scoped Pointwise Topology
namespace Green33IntervalBlocks
universe v

/-- Normalize the exact finite bound without discarding the number of scales. -/
theorem normalized_scales {N t : ℕ} [NeZero N] (A : Finset (ZMod N)) {ι : Type*}
    [DecidableEq ι] (label : ZMod N→ι) (L : Fin t→ℕ)
    (long : ∀ s,2≤L s) (valid : ∀ s,(2*L s)∣N ∨ 20000*L s≤N) :
    ((outputs A label (atSomeLength A label L)).card:ℝ)/N ≤
      (1-1/(2:ℝ)^t)*((A.card:ℝ)/Real.sqrt N)^2/2 := by
  let H :=  (outputs A label (atSomeLength A label L)).card
  have cap : 2*(2:ℝ)^t*H+(A.card:ℝ)^2≤(2:ℝ)^t*(A.card:ℝ)^2 := by
    dsimp only [H]
    exact_mod_cast multiscale_bound A label L long valid
  have n : 0<(N:ℝ) := by exact_mod_cast NeZero.pos N
  rw [div_pow,Real.sq_sqrt n.le]
  change (H:ℝ)/N≤_
  field_simp
  nlinarith

#check (Green33.green_33 : Green33StrictReduction.OrdinaryLimit)

/-- The frequent Green witnesses can simultaneously satisfy the density
ceiling for every partition, every finite number of scales and every
admissible choice of those scales. -/
theorem green_iff_multiscale_ceiling : Green33StrictReduction.OrdinaryLimit ↔
    ∀ ε : ℝ,0<ε → ∃ᶠ N : ℕ+ in atTop,∃ A : Finset (ZMod N), A+A=univ ∧
      |(A.card:ℝ)/Real.sqrt N-Real.sqrt 2|<ε ∧
      ∀ (ι : Type v) [DecidableEq ι] (label : ZMod N→ι) (t : ℕ) (L : Fin t→ℕ),
        (∀ s,2≤L s) → (∀ s,(2*L s)∣N.val ∨ 20000*L s≤N.val) →
        ((outputs A label (atSomeLength A label L)).card:ℝ)/N≤1-1/(2:ℝ)^t+ε := by
  constructor
  · intro g ε ep
    let d := min (ε/2) 1
    have dp : 0<d := lt_min (by positivity) (by norm_num)
    have de : d≤ε/2 := min_le_left ..
    have d1 : d≤1 := min_le_right ..
    apply (g d dp).mono
    rintro N ⟨A,full,sz⟩
    refine ⟨A,full,sz.trans_le (by linarith),?_⟩
    intro ι _ label t L long valid
    let r := (A.card:ℝ)/Real.sqrt N
    have rp : 0≤r := by dsimp [r]; positivity
    have rhi : r≤Real.sqrt 2+d := by dsimp [r]; linarith [(abs_lt.mp sz).2]
    have sq := Real.sq_sqrt (by norm_num : 0≤(2:ℝ))
    have root : Real.sqrt 2≤3/2 := by nlinarith [Real.sqrt_nonneg (2:ℝ)]
    have lim : r^2≤2+2*ε := by
      nlinarith [pow_le_pow_left₀ rp rhi 2,mul_le_mul_of_nonneg_right root dp.le,
        mul_le_mul_of_nonneg_right d1 dp.le]
    apply (normalized_scales A label L long valid).trans
    let b := 1-1/(2:ℝ)^t
    have d2 : (1:ℝ)≤2^t := one_le_pow₀ (by norm_num)
    have bp : 0≤b := sub_nonneg.mpr ((div_le_one (by positivity)).mpr d2)
    have b1 : b≤1 := sub_le_self _ (by positivity)
    change b*r^2/2≤b+ε
    nlinarith [mul_le_mul_of_nonneg_left lim bp,mul_le_mul_of_nonneg_right b1 ep.le]
  · intro h ε ep
    apply (h ε ep).mono
    rintro N ⟨A,full,sz,_⟩
    exact ⟨A,full,sz⟩

end Green33IntervalBlocks

open Filter
open scoped Topology
namespace Green33IntervalBlocks
/-- Covering asymptotically the entire group with such rectangles requires
coefficient at least 2. -/
theorem full_density {α : Type*} {l : Filter α} [NeBot l] (N k covered : α→ℕ)
    (positive : ∀ i,0<N i) (c : ℝ) (ratio : Tendsto (fun i => (k i:ℝ)/Real.sqrt (N i)) l (𝓝 c))
    (mass : Tendsto (fun i => (covered i:ℝ)/N i) l (𝓝 1))
    (charge : ∀ᶠ i in l,4*covered i≤k i^2) : 2≤c := by
  have ev : ∀ᶠ i in l,4*((covered i:ℝ)/N i)≤((k i:ℝ)/Real.sqrt (N i))^2 := by
    filter_upwards [charge] with i h
    have n : (0:ℝ)<N i := by exact_mod_cast positive i
    rw [div_pow,Real.sq_sqrt n.le,←mul_div_assoc,div_le_div_iff_of_pos_right n]
    exact_mod_cast h
  have h := le_of_tendsto_of_tendsto (tendsto_const_nhds.mul mass) (ratio.pow 2) ev
  have cp : 0≤c := ge_of_tendsto ratio (Eventually.of_forall fun i => by positivity)
  norm_num at h
  by_contra! low
  nlinarith [mul_lt_mul_of_pos_right low (by linarith : 0<c+2)]

end Green33IntervalBlocks

#print axioms Green33IntervalBlocks.atSomeLength
#print axioms Green33IntervalBlocks.multiscale_bound
#print axioms Green33IntervalBlocks.scale_budget
#print axioms Green33IntervalBlocks.linear_scale_budget
#print axioms Green33IntervalBlocks.single_scale_bound
#print axioms Green33IntervalBlocks.normalized_scales
#print axioms Green33IntervalBlocks.green_iff_multiscale_ceiling
#print axioms Green33IntervalBlocks.full_density
