import LychrelStoppingWindows

/-! Count disjoint windows in an entire decimal length class. -/
namespace LychrelNumbers.NineRuns

private theorem natural_ext {n m d : ℕ} (hn : width n=d) (hm : width m=d)
    (same : ∀ i < d, numDigit n i = numDigit m i) : n=m := by
  have eq : Nat.digits 10 n = Nat.digits 10 m := by
    apply List.ext_getElem (hn.trans hm.symm)
    intro i hi hj
    have h := congrArg Fin.val (same i (hn ▸ hi))
    change digit n i = digit m i at h
    unfold digit at h
    rw [← Nat.getD_digits _ _ (by decide : 2≤10),← Nat.getD_digits _ _ (by decide : 2≤10)] at h
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] using h
  calc
    n = Nat.ofDigits 10 (Nat.digits 10 n) := (Nat.ofDigits_digits _ _).symm
    _ = Nat.ofDigits 10 (Nat.digits 10 m) := congrArg (Nat.ofDigits 10) eq
    _ = m := Nat.ofDigits_digits _ _

noncomputable def earlyStarts (T d : ℕ) : Finset ℕ := by
  classical exact (Finset.range (10^d)).filter fun n => width n=d ∧ Early T n

/-- For each packed window there are at least ten choices for each of its interior
digit pairs that rule out every palindrome through time T. -/
theorem window_count {T B r d : ℕ} (hT : 0<T) (hd : d=2*(B*(2*T+3))+r) :
    (earlyStarts T d).card ≤ (100^(2*T+3)-10^(2*T))^B * 10^r := by
  classical
  let L := 2*T+3
  let c := B*L
  let W := {w : Window L // w ∉ Set.range (@seed (2*T))}
  have lp : 0 < L := by dsimp [L]; omega
  have hwidth : d=2*c+r := hd
  have prop {n : ℕ} (h : n∈earlyStarts T d) : width n=d ∧ Early T n :=
    (Finset.mem_filter.mp h).2
  let code (n : {n // n∈earlyStarts T d}) : (Fin B → W) × (Fin r → Decimal) :=
    (fun k => ⟨facingWindow n.val (k.val*L) L,by
      rintro ⟨v,hv⟩
      have edge : (k.val+1)*L ≤ c := Nat.mul_le_mul_right L k.isLt
      rw [Nat.add_mul,one_mul] at edge
      exact seed_obstruction hT (by rw [(prop n.property).1]; change k.val*L+L ≤ d; omega)
        v hv.symm (prop n.property).2⟩,
     fun j => numDigit n.val (c+j.val))
  have inject : Function.Injective code := by
    intro n m eq
    apply Subtype.ext
    obtain ⟨hn,_⟩ := prop n.property
    obtain ⟨hm,_⟩ := prop m.property
    apply natural_ext hn hm
    have pair (i : ℕ) (hi : i < c) :
        (numDigit n.val i,numDigit n.val (d-1-i)) = (numDigit m.val i,numDigit m.val (d-1-i)) := by
      let k : Fin B := ⟨i/L,(Nat.div_lt_iff_lt_mul lp).mpr hi⟩
      let j : Fin L := ⟨i%L,Nat.mod_lt _ lp⟩
      have cell := congrArg (fun p : (Fin B → W) × (Fin r → Decimal) => (p.1 k).val j) eq
      change (numDigit n.val (k.val*L+j.val),numDigit n.val (width n.val-1-(k.val*L+j.val))) =
        (numDigit m.val (k.val*L+j.val),numDigit m.val (width m.val-1-(k.val*L+j.val))) at cell
      have pos : k.val*L+j.val=i := by simpa [k,j,Nat.mul_comm] using Nat.div_add_mod i L
      rwa [pos,hn,hm] at cell
    intro i hi
    by_cases low : i<c
    · exact congrArg Prod.fst (pair i low)
    by_cases mid : i<c+r
    · let j : Fin r := ⟨i-c,by omega⟩
      have v := congrArg (fun p : (Fin B → W) × (Fin r → Decimal) => p.2 j) eq
      change numDigit n.val (c+j.val) = numDigit m.val (c+j.val) at v
      rwa [show c+j.val=i by dsimp [j]; omega] at v
    · have v := congrArg Prod.snd (pair (d-1-i) (by omega))
      simpa only [show d-1-(d-1-i)=i by omega] using v
  have total := Fintype.card_le_of_injective code inject
  have size : Fintype.card W = 100^L-10^(2*T) := by
    dsimp only [W]
    rw [Fintype.card_subtype_compl]
    have eq := Equiv.ofInjective (@seed (2*T)) (seed_injective _)
    have cnt := Fintype.card_congr eq
    change Fintype.card (Fin (2*T) → Decimal) = Fintype.card (Set.range (@seed (2*T))) at cnt
    rw [← cnt]
    simp [Window,Decimal]
  simpa [size,L,Decimal] using total

#print axioms LychrelNumbers.NineRuns.window_count
end LychrelNumbers.NineRuns
