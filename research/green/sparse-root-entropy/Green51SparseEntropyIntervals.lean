import Green51OneHolePopulationLogs
import Green51TwoTermHyperplaneCount

/-! # Joint finite entropy bounds for attaining rows, all second roots and all one-hole rows -/

open scoped Pointwise

namespace Green51SparseRootEntropy
open Finset Real Green51OneHoleRoots Green51BoundaryPairs Green51ExceptionalRoots Green51SparseRootExamples
open Green51HyperplaneAsymptotic Green51RootScarcity Module
open scoped Classical Pointwise

noncomputable def seedIndex (n : ℕ) := if h : 10 ≤ n then
  Classical.choose (two_counts (V:=Half n) h (by simp [Half])) else 0

theorem seed_facts {n : ℕ} (h : 10 ≤ n) :
    let s := seedIndex n
    s^2 ≤ 576*2^n ∧
      (∀ d, s≤ d → 1< d → (2^n-s).choose (d-s) ≤ (attainingRows (Half n) d).card) ∧
      ∀ k, 4*(s+2)≤ k → (4*2^n-4*(s+2)).choose (k-4*(s+2)) ≤ (uniqueRows (Half n) k).card := by
  dsimp only
  rw [seedIndex,dif_pos h]
  exact Classical.choose_spec (two_counts (V:=Half n) h (by simp [Half]))

theorem sparse_intervals {n d : ℕ} (large : 10 ≤ n) (room : 4*d≤2^n) (paid : seedIndex n+2< d) :
    let m : ℕ := 2^n
    let s := seedIndex n
    let L := Real.log ((m:ℝ)/d)
    let C := Real.log 8+1
    let A := (attainingRows (Half n) d).card
    let N := (irregularRows (Half n) (4*d)).card
    let U := (uniqueRows (Half n) (4*d)).card
    (0 < A ∧ 0 < N ∧ 0 < U) ∧
      (((d:ℝ)-s)*(L-C) ≤ Real.log A ∧ Real.log A ≤ Real.log N ∧
        Real.log N ≤ Real.log (overhead (4*d))+(d:ℝ)*(L+C)) ∧
      ((4*(d:ℝ)-4*(s+2))*(L-C) ≤ Real.log U ∧ Real.log U ≤ (4*(d:ℝ))*(L+C)) := by
  dsimp only
  let s := seedIndex n
  let m := 2^n
  have ls : s+2< d := paid
  have hd : 0< d := by omega
  have ds : d≤ m := by dsimp [m]; omega
  have hm : 0< m := hd.trans_le ds
  have rm : (0:ℝ)< m := by exact_mod_cast hm
  have rd : (0:ℝ)< d := by exact_mod_cast hd
  have hv : Fintype.card (Half n)=8*m := half_size n
  obtain ⟨_,numer,pop⟩ := seed_facts large
  have na := numer d (by omega) (by omega)
  have ab := (Nat.choose_pos (Nat.sub_le_sub_right ds s)).trans_le na
  have ai := card_le_card (attaining_subset (V:=Half n) d)
  have ib := ab.trans_le ai
  have pb := pop (4*d) (by omega)
  have ub := (Nat.choose_pos (Nat.sub_le_sub_right (show 4*d≤4*m by omega) (4*(s+2)))).trans_le pb
  refine ⟨⟨ab,ib,ub⟩,⟨?_,cast_log_upper ab ai,?_⟩,⟨?_,?_⟩⟩
  · have h := log_attaining_lower (V:=Half n) (n:=n) (s:=s) (by omega : s< d) room na
    change ((d-s:ℕ):ℝ)*Real.log ((m:ℝ)/(4*d)) ≤ _ at h
    rw [Nat.cast_sub (by omega : s≤ d),show (m:ℝ)/(4*d)=(m/d)/4 by ring,Real.log_div (by positivity) (by norm_num)] at h
    have c : Real.log 4 ≤ Real.log 8 + 1 := by linarith [Real.log_le_log (by norm_num : (0:ℝ)<4) (by norm_num : (4:ℝ)≤8)]
    exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left c _) (by exact_mod_cast (show (0:ℤ)≤(d:ℤ)-s by omega))) h
  · have h := log_irregular_upper hd ds hv ib
    rw [Nat.cast_mul,Nat.cast_ofNat,show (8*(m:ℝ))/d=(m/d)*8 by ring,Real.log_mul (by positivity) (by norm_num)] at h
    change _ ≤ Real.log (overhead (4*d))+(d:ℝ)*(Real.log ((m:ℝ)/d)+(Real.log 8+1))
    linarith
  · have h := log_population_lower (m:=m) (d:=d) (b:=4*(s+2)) (by omega) room pb
    rw [Nat.cast_sub (by omega : 4*(s+2)≤4*d)] at h
    push_cast at h
    rw [show (m:ℝ)/(4*d)=(m/d)/4 by ring,Real.log_div (by positivity) (by norm_num)] at h
    have c : Real.log 4 ≤ Real.log 8 + 1 := by linarith [Real.log_le_log (by norm_num : (0:ℝ)<4) (by norm_num : (4:ℝ)≤8)]
    have nn : 0≤4*(d:ℝ)-4*(s+2) := by exact_mod_cast (show (0:ℤ)≤4*(d:ℤ)-4*(s+2) by omega)
    exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left c _) nn) h
  · have h := log_population_upper hd ds hv ub
    have c := Real.log_le_log (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≤8)
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

end Green51SparseRootEntropy

#print axioms Green51SparseRootEntropy.seedIndex
#print axioms Green51SparseRootEntropy.seed_facts
#print axioms Green51SparseRootEntropy.sparse_intervals
