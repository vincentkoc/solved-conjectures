import Green39QuotientCouponRates
import Green39CyclicCoverFibres
import Green39ShiftedSliceComparison

/-! # First-coset occupancy under exact sampling without replacement -/

open Finset Filter Topology Real Green39QuotientCouponScales Green39QuotientCouponRates
open Green39ShiftedSliceComparison Green39QuotientHitLaw Green39IndependentSliceProbability
open Green39IndependentHitting Green39WeightedSubsetAverage Green39CyclicCoverFibres
open scoped Classical Pointwise

namespace Green39CouponSliceLaw

noncomputable def first (q d k : ℕ) : ℝ :=
  if good : 0 < q ∧ 0 < d then
    let : NeZero q := ⟨good.1.ne'⟩
    let : NeZero (q*d) := ⟨(Nat.mul_pos good.1 good.2).ne'⟩
    chance (fun A : Finset (ZMod (q*d)) => A+fibre (project (q:=q) (d:=d)) 0=univ) k
  else 0

theorem estimate {q d k : ℕ} (qp : 0 < q) (dp : 0 < d) (fit : k ≤ q*d) (s : ℝ)
    (pos : 0 < density s q k) (cap : inclusion s q d k ≤ 1/2) (logpos : 0 < log (q:ℝ)) :
    let p := inclusion s q d k
    let model := (1-(1-p)^d)^q
    let err := ((q*d:ℕ):ℝ)*p/(displacement q)^2
    (s=1 → first q d k ≤ model+err) ∧ (s= -1 → model-err ≤ first q d k) := by
  let : NeZero q := ⟨qp.ne'⟩
  let : NeZero (q*d) := ⟨(Nat.mul_pos qp dp).ne'⟩
  let f := project (q:=q) (d:=d)
  let T := fibre f 0
  let p := inclusion s q d k
  let D := displacement q
  have kr : 0 < (q:ℝ) := by exact_mod_cast qp
  have dr : 0 < (d:ℝ) := by exact_mod_cast dp
  have pp : 0 ≤ p := (div_pos pos dr).le
  have cp : 0 ≤ 1-p := by dsimp [p]; linarith only [cap]
  have Dp : 0 < D := div_pos kr logpos
  have cnt : T.card=d := by
    have eq := total f onto
    simp only [ZMod.card] at eq
    exact Nat.eq_of_mul_eq_mul_left qp eq.symm
  have model := law f onto (p:=p) (q:=1-p) (by ring)
  rw [cnt,ZMod.card] at model
  have mono : Monotone (fun A : Finset (ZMod (q*d)) => A+T=univ) := by
    intro A B inc h
    apply univ_subset_iff.mp
    rw [←h]
    exact Finset.add_subset_add_right inc
  have sz : Fintype.card (ZMod (q*d))=q*d := ZMod.card _
  have legal : k ≤ Fintype.card (ZMod (q*d)) := by simpa only [sz] using fit
  have mEq : avg p (1-p) univ (fun A : Finset (ZMod (q*d)) => mark (A+T=univ))=(1-(1-p)^d)^q := by
    simpa only [T,eq_univ_iff_forall,Finset.mem_add] using model
  have eq : first q d k = chance (fun A : Finset (ZMod (q*d)) => A+T=univ) k := by simp [first,qp,dp,T,f]
  have mean : ((q*d:ℕ):ℝ)*p=(k:ℝ)+s*D := by
    dsimp [p,inclusion,density,D,displacement]
    push_cast
    field_simp
  have err : ((q*d:ℕ):ℝ)*p*(1-p)/D^2 ≤ ((q*d:ℕ):ℝ)*p/D^2 := by
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    apply mul_le_of_le_one_right (by positivity)
    linarith only [pp]
  change (s=1 → _ ≤ _) ∧ (s= -1 → _ ≤ _)
  rw [eq]
  constructor
  · intro h
    have shift : (k:ℝ)+D ≤ (Fintype.card (ZMod (q*d)):ℝ)*p := by rw [sz,mean,h,one_mul]
    have bound := upper mono legal pp cp (by ring) Dp shift
    rw [sz,mEq] at bound
    exact bound.trans (add_le_add_right err _)
  · intro h
    have shift : (Fintype.card (ZMod (q*d)):ℝ)*p+D ≤ k := by rw [sz,mean,h,neg_one_mul];linarith
    have bound := lower mono legal pp cp (by ring) Dp shift
    rw [sz,mEq] at bound
    linarith only [bound,err]

theorem limit {q d k : ℕ → ℕ} {c : ℝ} (W : Window q d k c) (fit : ∀ᶠ j in atTop,k j ≤ q j*d j) :
    Tendsto (fun j => first (q j) (d j) (k j)) atTop (𝓝 (exp (-exp (-c)))) := by
  have lower := (all_hit_limit W (-1)).sub (transfer_error W (-1))
  have upper := (all_hit_limit W 1).add (transfer_error W 1)
  simp only [sub_zero,add_zero] at lower upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper
  · filter_upwards [fit,size_range W (-1)] with j size ⟨qp,dp,u,lp,cap⟩
    exact (estimate (by exact_mod_cast qp) (by exact_mod_cast dp) size (-1) u cap lp).2 rfl
  · filter_upwards [fit,size_range W 1] with j size ⟨qp,dp,u,lp,cap⟩
    exact (estimate (by exact_mod_cast qp) (by exact_mod_cast dp) size 1 u cap lp).1 rfl

#print axioms estimate
#print axioms limit

end Green39CouponSliceLaw
