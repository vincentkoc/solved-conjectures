import HosoyaCharacterWindowMeans

/-! Relative natural frequencies over auxiliary primes, assuming the
fixed-progression von Mangoldt theorem in its pinned notebook form. -/
namespace Arxiv.«2211.10788».HosoyaCharacterWindows
open Filter Finset PrimeObstruction
open Arxiv.«2501.03234».ThetaNaturalPrimeMeans Arxiv.«2501.03234».ThetaConditionalRows
open scoped Topology Classical

noncomputable def frequency (P : ℕ→Prop) (x : ℕ) : ℝ :=
  ((x.primesLE.filter P).card:ℝ)/x.primeCounting

theorem pattern_frequency_of_pnt (hAP : ProgressionMangoldt) {ι : Type*}
    (T : Finset ι) (a : ι→ℕ) (s : ι→ℤ) {m r : ℕ} (hm : 0 < m) (hr : r.Coprime m)
    (pos : ∀ i∈T,0<a i) (priv : privateOdd T a m) (sign : ∀ i∈T,s i=1 ∨ s i= -1) :
    Tendsto (frequency (pattern T a s m r)) atTop (𝓝 (1/((2:ℝ)^T.card*m.totient))) := by
  let D := jointPeriod T a m
  obtain ⟨dp,md,four,period⟩ := jointPeriod_spec T a hm pos
  let : NeZero D := ⟨dp.ne'⟩
  let : NeZero m := ⟨hm.ne'⟩
  have per := pattern_period T a s r md four period
  have lim := periodic_prime_mean hAP per
  have cnt := private_odd_count T a s m r md four period priv sign
  let A := cell (baseClass (D:=D) m r) (fun i => unitSymbol (a i:ℤ)) s T
  let C := univ.filter (baseClass (D:=D) m r)
  have cc : (2:ℝ)^T.card*A.card=C.card := by exact_mod_cast cnt
  have b := mean_base md hr
  change (C.card:ℝ)/D.totient=1/(m.totient:ℝ) at b
  have dpos : 0<(D.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr dp
  have mpos : 0<(m.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm
  have value : (A.card:ℝ)/D.totient=1/((2:ℝ)^T.card*m.totient) := by
    rw [div_eq_div_iff dpos.ne' (by positivity),one_mul]
    rw [div_eq_div_iff dpos.ne' mpos.ne',one_mul] at b
    calc _ = ((2:ℝ)^T.card*A.card)*m.totient := by ring
         _ = _ := by rw [cc,b]
  rw [mean_cells T a s m r four,value] at lim
  apply lim.congr
  intro x
  simp only [frequency,primeMean,indicator,Finset.sum_boole]

#print axioms pattern_frequency_of_pnt
end Arxiv.«2211.10788».HosoyaCharacterWindows
