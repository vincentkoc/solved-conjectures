import ThetaHardyBoundedRowValues
import ThetaHardySignedTailApproximation

/-! Uniform approximation of every even original row and every bounded subtotal by signed reciprocal values. -/
noncomputable section
open Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyBoundedRowGeometry
open ThetaHardyBoundedRowValues
open ThetaHardyExtremeCutoff (cost)
open ThetaHardySignedTailApproximation (signedRows)
open ThetaSignedRowRemainder (evenRows)
open ThetaExtremeHardyLabels ThetaHardyFareyEstimate ThetaRationalRows ThetaDiagonal

theorem row_value {p h : ℕ} [Fact p.Prime] (odd : p%2=1) (mem : h∈evenRows p) :
    ∃ a∈atoms,|(S' h p:ℝ)-(p:ℝ)*a|≤cost p := by
  obtain ⟨u,v,hu,uN,hv,vN,hc,rfl⟩ := of_source odd mem
  have sp := Nat.sqrt_lt_self (Fact.out : p.Prime).one_lt
  have e := individual odd hu hv hc (unit p u) (unit p v)
    (unit_coe hu (uN.trans_lt sp)) (unit_coe hv (vN.trans_lt sp))
  let b : ℝ := if u%2=1 ∧ v%2=1 then ((u*v:ℕ):ℝ)⁻¹ else 0
  have eq : (if u%2=1 ∧ v%2=1 then (p:ℝ)/(u*v:ℕ) else 0)=(p:ℝ)*b := by
    unfold b;split_ifs <;> simp [div_eq_mul_inv]
  have hC : 2*((u:ℝ)+v)+2≤cost p := by
    unfold cost
    push_cast
    have x : (u:ℝ)≤p.sqrt := by exact_mod_cast uN
    have y : (v:ℝ)≤p.sqrt := by exact_mod_cast vN
    linarith
  rw [eq] at e
  let s : ℝ := sign (slope p u v)
  have signs : s=1 ∨ s = -1 := by dsimp only [s,ThetaDiagonal.sign];split_ifs <;> norm_num
  have atom : s*b∈atoms := by
    unfold b
    split_ifs
    · rcases signs with pos|neg
      · simpa only [pos,one_mul] using positive_atom (u*v)
      · simpa only [neg,neg_one_mul] using negative_atom (u*v)
    · simpa only [mul_zero] using zero_atom
  refine ⟨s*b,atom,?_⟩
  rw [source_value odd,Int.cast_mul]
  change |s*(row (slope p u v):ℝ)-(p:ℝ)*(s*b)|≤_
  rw [show s*(row (slope p u v):ℝ)-(p:ℝ)*(s*b)=s*((row (slope p u v):ℝ)-(p:ℝ)*b) by ring,abs_mul,
    show |s|=1 by rcases signs with e|e <;> simp [e],one_mul]
  exact e.trans hC

theorem subtotal {p : ℕ} [Fact p.Prime] (odd : p%2=1) (A : Finset ℕ) (sub : A⊆evenRows p) :
    ∃ a∈sums A.card,|signedRows p A-(p:ℝ)*a|≤(A.card:ℝ)*cost p := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨0,rfl,by simp [signedRows]⟩
  | @insert h A fresh ih =>
    obtain ⟨x,hx,u⟩ := row_value odd (sub (mem_insert_self ..))
    obtain ⟨y,hy,v⟩ := ih ((subset_insert ..).trans sub)
    rw [card_insert_of_notMem fresh]
    refine ⟨x+y,add hx hy,?_⟩
    rw [signedRows,sum_insert fresh]
    change |(S' h p:ℝ)+signedRows p A-(p:ℝ)*(x+y)|≤_
    rw [show (S' h p:ℝ)+signedRows p A-(p:ℝ)*(x+y)=((S' h p:ℝ)-p*x)+(signedRows p A-p*y) by ring]
    apply (abs_add_le ..).trans ((add_le_add u v).trans_eq _)
    push_cast
    ring

end Arxiv.«2501.03234».ThetaHardyBoundedRowGeometry
#print axioms Arxiv.«2501.03234».ThetaHardyBoundedRowGeometry.row_value
#print axioms Arxiv.«2501.03234».ThetaHardyBoundedRowGeometry.subtotal
