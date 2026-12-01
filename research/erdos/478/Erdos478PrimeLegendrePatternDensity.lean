import Erdos478LiteralLegendreWordCounts
import Mathlib.Topology.Instances.Real.Lemmas

/-! Natural positive starts and the original prime filter. A fixed
finite sign mask has density 2 to the negative number of its offsets. -/
namespace Erdos478.FactorialSignWords
open Finset Filter
open scoped BigOperators Topology Classical

theorem literal_discrepancy (S : Finset ℕ) (K H : ℕ) (height : ∀ i∈S,i≤K) :
    ∃ N : ℕ,∀ (p : ℕ) [Fact p.Prime],N≤p → ∀ e : ℕ → ℤ,(∀ i∈S,e i=1 ∨ e i= -1) →
      (H:ℤ)*|(2:ℤ)^S.card*(starts p K S e).card-p|≤p := by
  obtain ⟨N,cyc⟩ := cyclic_discrepancy S (2*H)
  let L := 2^S.card
  refine ⟨max N (2*H*L*(K+1)),?_⟩
  intro p inst large e signs
  have cyclic := cyc p ((le_max_left ..).trans large) e signs
  obtain ⟨a,b⟩ := literal_count_error p K S height e
  let A : ℤ := (starts p K S e).card
  let B : ℤ := signCount p S e
  let w : ℤ := 2^S.card
  have hA : A≤B := by dsimp [A,B];exact_mod_cast a
  have hB : B≤A+(K+1:ℕ) := by dsimp [A,B];exact_mod_cast b
  have w0 : 0≤w := by dsimp [w];positivity
  have diff : |w*A-p|≤|w*B-p|+w*(K+1:ℕ) := by
    have eq : w*A-p=(w*B-p)-w*(B-A) := by ring
    rw [eq]
    refine (abs_sub _ _).trans (add_le_add (le_refl _) ?_)
    rw [abs_mul,abs_of_nonneg w0,abs_of_nonneg (by omega : 0≤B-A)]
    exact mul_le_mul_of_nonneg_left (by omega) w0
  have loss : (2:ℤ)*H*w*(K+1)≤p := by dsimp [w];exact_mod_cast (show 2*H*2^S.card*(K+1)≤p from (le_max_right N (2*H*L*(K+1))).trans large)
  change ((2*H:ℕ):ℤ)*|w*B-p|≤p at cyclic
  push_cast at cyclic
  have amp := mul_le_mul_of_nonneg_left diff (by positivity : 0≤(H:ℤ))
  change (H:ℤ)*|w*A-p|≤p
  push_cast at amp
  nlinarith only [amp,loss,cyclic]

noncomputable def positiveCount (p K : ℕ) (S : Finset ℕ) (e : ℕ → ℤ) :=
  if hp : p.Prime then letI : Fact p.Prime := ⟨hp⟩; (starts p K S e).card else 0

theorem normalized_bound {A P L H : ℝ} (p : 0<P) (l : 1≤L) (h : 0<H) (bound : H*|L*A-P|≤P) :
    |A/P-1/L|≤1/H := by
  have pl : 0<L := by linarith
  have eq : A/P-1/L=(L*A-P)/(P*L) := by field_simp
  rw [eq,abs_div,abs_of_pos (mul_pos p pl)]
  have small : |L*A-P|≤P/H := (le_div_iff₀ h).mpr (by simpa only [mul_comm] using bound)
  calc
    _ ≤ (P/H)/(P*L) := div_le_div_of_nonneg_right small (mul_nonneg p.le pl.le)
    _ = (1/H)/L := by field_simp
    _ ≤ _ := div_le_self (by positivity) l

theorem prime_word_frequency (S : Finset ℕ) (K : ℕ) (height : ∀ i∈S,i≤K) (e : ℕ → ℤ) (signs : ∀ i∈S,e i=1 ∨ e i= -1) :
    Tendsto (fun p : ℕ ↦ (positiveCount p K S e:ℝ)/p)
      (atTop ⊓ principal {p : ℕ | p.Prime}) (𝓝 (1/(2:ℝ)^S.card)) := by
  rw [Metric.tendsto_nhds]
  intro ε pe
  obtain ⟨H,hH⟩ := exists_nat_gt (1/ε)
  have pos : 0<(H:ℝ) := (by positivity : (0:ℝ)<1/ε).trans hH
  obtain ⟨N,law⟩ := literal_discrepancy S K H height
  rw [eventually_inf_principal]
  filter_upwards [eventually_ge_atTop N] with p big hp
  have pr : p.Prime := hp
  let : Fact p.Prime := ⟨pr⟩
  rw [Real.dist_eq,positiveCount,dif_pos pr]
  have ebound : (H:ℝ)*|(2:ℝ)^S.card*(starts p K S e).card-p|≤p := by exact_mod_cast law p big e signs
  have upper := normalized_bound (by exact_mod_cast pr.pos : 0<(p:ℝ)) (one_le_pow₀ (by norm_num : (1:ℝ)≤2)) pos ebound
  exact upper.trans_lt ((div_lt_iff₀ pos).mpr (by have := (div_lt_iff₀ pe).mp hH;linarith only [this,mul_comm (H:ℝ) ε]))

end Erdos478.FactorialSignWords

#print axioms Erdos478.FactorialSignWords.literal_discrepancy
#print axioms Erdos478.FactorialSignWords.positiveCount
#print axioms Erdos478.FactorialSignWords.normalized_bound
#print axioms Erdos478.FactorialSignWords.prime_word_frequency
