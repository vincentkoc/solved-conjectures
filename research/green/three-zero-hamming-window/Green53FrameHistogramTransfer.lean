import Green53RelativeParityReadings
import Green53FrameTrialTransfer

/-! # Transferring a uniform word bound to simultaneous parity tests in other frames -/

open scoped Pointwise

open Finset Green53BasisHoles Green53MedianAffineBlocking Green53MedianQuotientThreshold
namespace Green53ThreeZeroHammingWindow
open scoped Classical
local notation "F" => ZMod 2

theorem uniform_second {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] (P : Y→Prop) :
    mass (fun z : X×Y => P z.2)=mass P := by
  have h : mass (fun _ : X => True)=1 := by simp [mass,Fintype.card_ne_zero]
  calc
    _ = mass (fun z : X×Y => True ∧ P z.2) := mass_ext fun _ => by simp
    _ = _ := by rw [mass_pair (fun _ : X => True) P,h,one_mul]

theorem relative_size (k n : ℕ) :
    (Fintype.card (Frame n × (Fin n→Fin k→Cube n)):ℝ)≤4^k*Fintype.card (Fin (k+1)→Frame n) := by
  have single := pow_le_pow_left₀ (by positivity) (frame_sample_floor n) k
  have exchange : (((2:ℝ)^n)^k)^n=(((2:ℝ)^n)^n)^k := by simp only [←pow_mul]; congr 1; ring
  simp only [Fintype.card_prod,Fintype.card_pi,prod_const,card_univ,Fintype.card_fin,ZMod.card,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [exchange,pow_succ (Fintype.card (Frame n):ℝ)]
  rw [mul_pow] at single
  calc
    _ ≤ (Fintype.card (Frame n):ℝ)*(4^k*Fintype.card (Frame n)^k) :=
      mul_le_mul_of_nonneg_left single (by positivity)
    _ = _ := by ring

theorem labels_surjective {n k : ℕ} (pos : 0<n) : Function.Surjective (parity_labels (n:=n) (k:=k)) := by
  intro a
  let j : Fin n := ⟨0,pos⟩
  refine ⟨fun l => a l • unit_word j,funext fun l => ?_⟩
  change parity_form n (a l • unit_word j)=a l
  rw [map_smul,parity_unit,smul_eq_mul,mul_one]

theorem chart_tail {n k : ℕ} (pos : 0<n) (i : Fin (k+1)) (s : ℕ) :
    mass (fun b : Fin (k+1)→Frame n => s≤(survivors b i).card) ≤
      4^k*2^k*(1+1/(2:ℝ)^k)^n/2^s := by
  let P (y : Fin n→Cube k) := ∃ a,s≤occupancy y a
  let Q (X : Fin n→Fin k→Cube n) := P (fun j => parity_labels (X j))
  have inc (b : Fin (k+1)→Frame n) (bad : s≤(survivors b i).card) :
      Q ((relative_samples i b).2) := by
    obtain ⟨a,ha⟩ := survivors_histogram b i
    exact ⟨a,bad.trans ha⟩
  have le := sample_restriction (relative_samples (n:=n) i) (relative_injective i) _ (fun z => Q z.2) inc
    (4^k) (relative_size k n)
  have word : mass Q=mass P := word_pull parity_labels (labels_surjective pos) (Fin n) P
  rw [uniform_second,word] at le
  have hist : mass P≤2^k*(1+1/(2:ℝ)^k)^n/2^s := by
    simpa [P,Fintype.card_pi,ZMod.card] using histogram_mass (A:=Cube k) n s
  exact (le.trans (mul_le_mul_of_nonneg_left hist (by positivity))).trans_eq (by ring)

end Green53ThreeZeroHammingWindow

#print axioms Green53ThreeZeroHammingWindow.uniform_second
#print axioms Green53ThreeZeroHammingWindow.relative_size
#print axioms Green53ThreeZeroHammingWindow.labels_surjective
#print axioms Green53ThreeZeroHammingWindow.chart_tail
