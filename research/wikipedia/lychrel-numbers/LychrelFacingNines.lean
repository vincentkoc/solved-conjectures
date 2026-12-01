import LychrelCarryColumns

/-! Persistence of mirrored nines under both possible changes of decimal length. -/
namespace LychrelNumbers.NineRuns

/-- A facing interval of nines survives an addition after deleting one paired position
at each end, whether or not a new leading digit appears. -/
theorem facing_nines_persist {d a b e : ℕ} (C : Columns d) (he : e ≤ 1) (hb : b ≤ d)
    (h : ∀ i, a ≤ i → i < b → C.sum i = 18)
    {j : ℕ} (haj : a < j) (hjb : j+1 < b) :
    C.out j = 9 ∧ C.out (d+e-1-j) = 9 := by
  have consecutive {k : ℕ} (hk : 0 < k) (hd : k < d)
      (h0 : C.sum (k-1) = 18) (h1 : C.sum k = 18) : C.out k = 9 := by
    have eq : k-1+1 = k := by omega
    have hh := interior_nine C (j:=k-1) (by omega) h0 (eq.symm ▸ h1)
    rwa [eq] at hh
  constructor
  · exact consecutive (by omega) (by omega) (h _ (by omega) (by omega)) (h _ (by omega) (by omega))
  · let k := d+e-1-j
    have hk : 0 < k := by dsimp [k]; omega
    have hd : k < d := by dsimp [k]; omega
    have mirrored {i : ℕ} (hi : i < d) (hlo : a ≤ d-1-i) (hhi : d-1-i < b) : C.sum i = 18 :=
      (C.symmetric i hi).symm.trans (h _ hlo hhi)
    apply consecutive hk hd
    · apply mirrored (by omega) <;> dsimp [k] <;> omega
    · apply mirrored hd <;> dsimp [k] <;> omega

#print axioms LychrelNumbers.NineRuns.facing_nines_persist
end LychrelNumbers.NineRuns
