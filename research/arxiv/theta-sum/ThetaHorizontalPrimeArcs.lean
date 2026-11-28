import ThetaHorizontalRationalArcs
import ThetaShortDivisorDyadic

/-! A uniform count of horizontal rows lying in narrow rational arcs at an actual prime. -/
namespace Arxiv.«2501.03234».ThetaHorizontalPrimeArcs
open Finset Real Filter ThetaHorizontalRationalArcs ThetaShortDivisorDyadic
noncomputable section

theorem nonzero {p j q : ℕ} (hp : p.Prime) (hj : 0<j) (hj' : j<p) (hq : 0<q) (hq' : q<p)
    (v : ℤ) : value p j (q,v)≠0 := by
  intro he
  have h : (p:ℤ)∣(q:ℤ)*j := ⟨-v,by dsimp [value] at he;linarith⟩
  have hh : p∣q*j := by exact_mod_cast h
  rcases hp.dvd_mul.mp hh with h|h
  · exact hq'.not_ge (Nat.le_of_dvd hq h)
  · exact hj'.not_ge (Nat.le_of_dvd hj h)

theorem size {p j Q H : ℕ} (hp : 2≤p) (hj : j≤p) (hQ : Q≤p) (hH : H≤p)
    {w : ℕ×ℤ} (hw : w∈forms Q H) : (value p j w).natAbs≤p^3 := by
  obtain ⟨hq,hv⟩ := mem_product.mp hw
  have hq' := (mem_Icc.mp hq).2.trans hQ
  have hv' : w.2.natAbs≤H := by
    have hh := (abs_le.mpr (mem_Icc.mp hv))
    exact_mod_cast (show (w.2.natAbs:ℤ)≤(H:ℤ) by rw [Int.natCast_natAbs];exact hh)
  have H₁ := Int.natAbs_add_le ((p:ℤ)*w.2) ((w.1:ℤ)*j)
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at H₁
  apply H₁.trans
  have h₁ := Nat.mul_le_mul_left p (hv'.trans hH)
  have h₂ := Nat.mul_le_mul hq' hj
  nlinarith only [h₁,h₂,Nat.mul_le_mul_right (p*p) hp]

theorem shell {B : ℝ} {σ δ : ℝ} (hσ : 1/2<σ) (ht : σ≤1) (hδ : 0<δ) :
    ∀ᶠ k : ℕ in atTop,∀ p j Q H : ℕ,p.Prime → _root_.Odd p → 2^k<p → 0<j → j<p →
      Q<p → H≤p → log (p:ℝ)≤B*((k:ℝ)+1)^2 →
      ((flagged p j (2^k) Q H).card:ℝ)≤(Q:ℝ)*(2*H+1)*((2:ℝ)^k)^(σ+δ) := by
  filter_upwards [uniform (B:=3*B) hσ ht hδ] with k h
  intro p j Q H hp ho hs hj hj' hQ hH hlog
  have hu (w : ℕ×ℤ) (hw : w∈forms Q H) : value p j w≠0 :=
    nonzero hp hj hj' (mem_Icc.mp (mem_product.mp hw).1).1 ((mem_Icc.mp (mem_product.mp hw).1).2.trans_lt hQ) _
  apply count _ hu
  · intro w hw
    have hm : 0<(value p j w).natAbs := Int.natAbs_pos.mpr (hu _ hw)
    have hsize : ((value p j w).natAbs:ℝ)≤(p:ℝ)^3 := by exact_mod_cast size hp.two_le hj'.le hQ.le hH hw
    have hlog' := log_le_log (by exact_mod_cast hm : (0:ℝ)<(value p j w).natAbs) hsize
    rw [log_pow,Nat.cast_ofNat] at hlog'
    apply h _ hm
    nlinarith only [hlog',hlog]
  · intro d hd
    have hfour : p.Coprime 4 := ho.coprime_two_right.mul_right ho.coprime_two_right
    exact hfour.mul_right (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
      (mem_Icc.mp hd).1 ((mem_Icc.mp hd).2.trans_lt hs)))

#print axioms nonzero
#print axioms shell
end
end Arxiv.«2501.03234».ThetaHorizontalPrimeArcs
