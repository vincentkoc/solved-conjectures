import Green94IntervalSweep

/-! Add the limit translate explicitly. The closed terminal interval includes
the endpoint at which infinitely many half-open slices can accumulate. -/

open Set MeasureTheory Filter Topology Green94IntervalSweep

namespace Green94InfiniteGapLoss

theorem union_slices {s : ℕ → ℝ} {t l : ℝ} (hs : Monotone s) (h : Tendsto s atTop (𝓝 t))
    (hb : ∀ n, s n < t) :
    (⋃ n, Ioc (s n) (s n+l)) ∪ Icc t (t+l) =
      (⋃ n, slice s l n) ∪ Icc t (t+l) := by
  ext x
  simp only [mem_union,mem_iUnion]
  constructor
  · rintro (⟨n,hx⟩|hx)
    · by_cases xt : x < t
      · obtain ⟨m,hm⟩ := (h.eventually (Ioi_mem_nhds xt)).exists
        let i := Nat.find (show ∃ k, x ≤ s k from ⟨m,hm.le⟩)
        have hi : x ≤ s i := Nat.find_spec (p:=fun k => x ≤ s k) _
        have hni : n < i := by
          by_contra! h'
          exact (not_lt_of_ge (hi.trans (hs h'))) hx.1
        have hip : i-1 < i := by omega
        have low : s (i-1) < x := lt_of_not_ge (Nat.find_min (p:=fun k => x ≤ s k) _ hip)
        have high : x ≤ s (i-1)+l := hx.2.trans (add_le_add_left (hs (show n ≤ i-1 by omega)) _)
        exact Or.inl ⟨i-1,low,le_min high (by simpa [show i-1+1=i by omega] using hi)⟩
      · exact Or.inr ⟨le_of_not_gt xt,hx.2.trans (add_le_add_left (hb n).le _)⟩
    · exact Or.inr hx
  · rintro (⟨n,hx⟩|hx)
    · exact Or.inl ⟨n,hx.1,hx.2.trans (min_le_left _ _)⟩
    · exact Or.inr hx

theorem total {s : ℕ → ℝ} {t l : ℝ} (hs : Monotone s) (h : Tendsto s atTop (𝓝 t))
    (hb : ∀ n, s n < t) :
    volume ((⋃ n, Ioc (s n) (s n+l)) ∪ Icc t (t+l)) =
      (∑' n,ENNReal.ofReal (min l (s (n+1)-s n)))+ENNReal.ofReal l := by
  rw [union_slices hs h hb]
  have hd : Disjoint (⋃ n, slice s l n) (Icc t (t+l)) := by
    apply Set.disjoint_left.mpr
    intro x hx ht
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    exact (not_lt_of_ge ht.1) ((hn.2.trans (min_le_right _ _)).trans_lt (hb _))
  rw [measure_union hd measurableSet_Icc,Real.volume_Icc,add_sub_cancel_left,
    measure_iUnion (disjoint_slices hs l) (fun _ => measurableSet_Ioc)]
  simp_rw [width]

end Green94InfiniteGapLoss
