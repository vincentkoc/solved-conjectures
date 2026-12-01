import SparseRulerWichmannMarks

/-! Realization of successor certificates by differences of the original gap-list marks. -/
namespace SparseRuler.ReflectionBounds

private def Occupied (r s : ℕ) (z : ℤ) : Prop :=
  ∃ n ∈ marks (wichmannGaps r s), (n : ℤ)=z

private theorem at_left (r s : ℕ) (i : ℤ) (hi : 0 ≤ i) (hu : i ≤ r) :
    Occupied r s i :=
  ⟨i.toNat,mark_left_edge r s _ (by omega),by omega⟩

private theorem at_left_rail (r s : ℕ) (i : ℤ) (hi : 0 ≤ i) (hu : i ≤ (r : ℤ)+1) :
    Occupied r s (i*b r) := by
  refine ⟨_,mark_left_rail r s i.toNat (by omega),?_⟩
  push_cast
  rw [Int.toNat_of_nonneg hi]

private theorem at_middle (r s : ℕ) (j : ℤ) (hj : 0 ≤ j) (hu : j ≤ s) :
    Occupied r s (((r : ℤ)+1)*b r+j*step r) := by
  refine ⟨_,mark_middle r s j.toNat (by omega),?_⟩
  push_cast
  rw [Int.toNat_of_nonneg hj]

private theorem at_right_rail (r s : ℕ) (k : ℤ) (hk : 0 ≤ k) (hu : k ≤ (r : ℤ)+1) :
    Occupied r s (((r : ℤ)+1)*b r+s*step r+k*c r) := by
  refine ⟨_,mark_right_rail r s k.toNat (by omega),?_⟩
  push_cast
  rw [Int.toNat_of_nonneg hk]

private theorem at_right (r s : ℕ) (v : ℤ) (hv : 0 ≤ v) (hu : v ≤ r) :
    Occupied r s (((r : ℤ)+1)*b r+s*step r+((r : ℤ)+1)*c r+v) := by
  refine ⟨_,mark_right_edge r s v.toNat (by omega),?_⟩
  push_cast
  rw [Int.toNat_of_nonneg hv]

private theorem measure {r s : ℕ} {u v x : ℤ} (hu : Occupied r s u) (hv : Occupied r s v)
    (eq : u-v=x) : x ∈ differences (marks (wichmannGaps r s)) := by
  obtain ⟨a,ha,rfl⟩ := hu
  obtain ⟨b,hb,rfl⟩ := hv
  exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,eq⟩

theorem span_measured {r s : ℕ} {x : ℤ} (cert : Span r s x) :
    x ∈ differences (marks (wichmannGaps r s)) := by
  cases cert with
  | leftMid i j hi hu hj hv =>
    exact measure (at_middle r s j hj hv) (at_left_rail r s (r+1-i) (by omega) (by omega)) (by ring)
  | midRight j k hj hv hk hu =>
    exact measure (at_right_rail r s k hk hu) (at_middle r s (s-j) (by omega) (by omega)) (by ring)
  | across i k hi hu hk hv =>
    exact measure (at_right_rail r s k hk hv) (at_left_rail r s (r+1-i) (by omega) (by omega)) (by ring)
  | midLeftEdge j e hj hu he hv =>
    exact measure (at_middle r s j hj hu) (at_left r s e he hv) (by ring)
  | railRightEdge i v hi hu hv hw =>
    exact measure (at_right r s v hv hw) (at_left_rail r s (r+1-i) (by omega) (by omega)) (by ring)
  | midRightEdge j v hj hu hv hw =>
    exact measure (at_right r s v hv hw) (at_middle r s (s-j) (by omega) (by omega)) (by ring)
  | rightEdge k v hk hu hv hw =>
    exact measure (at_right r s v hv hw) (at_right_rail r s (r+1-k) (by omega) (by omega)) (by ring)
  | acrossLeftEdge k e hk hu he hv =>
    exact measure (at_right_rail r s k hk hu) (at_left r s e he hv) (by ring)
  | leftEdge i e hi hu he hv =>
    exact measure (at_left_rail r s i hi hu) (at_left r s e he hv) (by ring)

theorem wichmann_complete (r s : ℕ) (hr : 1 ≤ r) : IsComplete (wichmannGaps r s) := by
  apply Finset.isDifferenceBasis_iff.mpr
  intro n hn
  have lim : (n : ℤ) ≤ top r s := by
    have he := Finset.mem_range.mp hn
    rw [wichmannGaps_sum] at he
    have eq : top r s = ((4*r*(r+s+2)+3*(s+1) : ℕ) : ℤ) := by
      push_cast
      dsimp [top,b,c,step]
      ring
    rw [eq]
    omega
  obtain ⟨⟨a,b⟩,hab,eq⟩ := Finset.mem_image.mp (span_measured (r:=r) (s:=s)
    (spans_interval (by exact_mod_cast hr) (by positivity) n lim))
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
  exact ⟨a,ha,b,hb,by dsimp at eq; omega⟩

#print axioms SparseRuler.ReflectionBounds.span_measured
#print axioms SparseRuler.ReflectionBounds.wichmann_complete
end SparseRuler.ReflectionBounds
