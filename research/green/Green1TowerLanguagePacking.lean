import Green1DyadicBoundaryStates
import Green1FourLayerMaxima

/-! Boundary profiles are attained exactly by legal words. -/

open Green1DyadicWindowTransfers Green1DyadicBoundaryStates Green1StateProfiles Green1FourLayerMaxima

namespace Green1TowerLanguagePacking

theorem upper_word (w : List Digit) (hw : Legal w) : size w+1 ≤ scores w.length (front w) := by
  induction w with
  | nil => decide
  | cons a w ih =>
    have prev := ih hw.2
    have hp : 0 < scores w.length (front w) := by omega
    have pick := (peak_le.mp (le_rfl : step (scores w.length) (front (a::w)) ≤ _)) (atLayer w 2)
    change gain (scores w.length) (front (a::w)) (atLayer w 2) ≤ _ at pick
    rw [gain, ← block_cons, if_pos hw.1, pred_cons, bonus_cons, lift, if_neg hp.ne'] at pick
    change weight a.val+size w+1 ≤ step (scores w.length) (front (a::w))
    omega

theorem attaining (n : ℕ) (t : State) (ht : scores n t ≠ 0) :
    ∃ w : List Digit, w.length=n ∧ Legal w ∧ front w=t ∧ size w+1=scores n t := by
  induction n generalizing t with
  | zero =>
    have h : t=0 := by by_contra e; simp [scores,e] at ht
    subst t
    exact ⟨[],rfl, trivial,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨h,hh⟩ := peak_mem (gain (scores n) t)
    change gain (scores n) t h = scores (n+1) t at hh
    have pos : gain (scores n) t h ≠ 0 := hh ▸ ht
    have ok : allowed (window t h) = true := by
      by_contra e
      simp [gain,e] at pos
    have ps : scores n (predecessor t h) ≠ 0 := by
      intro e
      simp [gain,ok,e,lift] at pos
    obtain ⟨w,hl,hw,he,hs⟩ := ih _ ps
    obtain ⟨hf,hh'⟩ := rebuild he
    refine ⟨low t :: w, by simp [hl], ⟨?_,hw⟩, hf, ?_⟩
    · rwa [block_cons,hf,hh']
    · rw [← hh, gain, if_pos ok, lift, if_neg ps, ← hs]
      change weight (t.val%8)+size w+1=size w+1+weight (t.val%8)
      omega

def maximum (n : ℕ) : ℕ := Finset.univ.sup (scores n)

theorem score_le (n : ℕ) (t : State) : scores n t ≤ maximum n :=
  Finset.le_sup (s := Finset.univ) (f := scores n) (Finset.mem_univ t)

theorem maximum_mem (n : ℕ) : ∃ t, scores n t = maximum n := by
  obtain ⟨t,_,ht⟩ := Finset.exists_mem_eq_sup Finset.univ (Finset.univ_nonempty : (Finset.univ : Finset State).Nonempty) (scores n)
  exact ⟨t,ht.symm⟩

theorem maximum_period (n : ℕ) : maximum (9+n+4) = lift 5 (maximum (9+n)) := by
  obtain ⟨u,hu⟩ := maximum_mem (9+n+4)
  obtain ⟨v,hv⟩ := maximum_mem (9+n)
  have mono {a b : ℕ} (h : a ≤ b) : lift 5 a ≤ lift 5 b := by
    by_cases ha : a=0 <;> by_cases hb : b=0 <;> simp_all [lift]
  apply le_antisymm
  · rw [← hu,period]
    exact mono (score_le _ _)
  · rw [← hv,← period]
    exact score_le _ _

theorem initial_max {n : ℕ} (hn : n < 13) : maximum n = sizes[n]?.getD 0+1 := by
  obtain ⟨up,t,et⟩ := base_peaks ⟨n,hn⟩
  change ∀ t : State, entry n t ≤ _ at up
  change entry n t = _ at et
  rw [exact_entry (by omega : n≤13)] at et up
  exact le_antisymm (Finset.sup_le fun i _ => up i) (et ▸ score_le n t)

end Green1TowerLanguagePacking
