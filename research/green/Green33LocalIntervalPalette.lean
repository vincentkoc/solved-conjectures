import Green33IntervalBandCuts

/-! Parts of sizes between s and 4s occupy at most three consecutive octaves. -/
open Finset
namespace Green33GeometricCells
open Green33IntervalBlocks
variable {N : ℕ} [NeZero N] {ι : Type*} [DecidableEq ι]

private theorem octave_range {s u : ℕ} (pos : 0<s) (lo : s≤u) (hi : u<4*s) :
    s.log2 ≤ u.log2 ∧ u.log2 < s.log2+3 := by
  have up : u≠0 := by omega
  refine ⟨(Nat.le_log2 up).mpr ((Nat.log2_self_le pos.ne').trans lo),?_⟩
  have e := Nat.lt_log2_self (n:=s)
  have l : u < 2^(s.log2+3) := by
    rw [show s.log2+3=(s.log2+1)+2 by omega,pow_add]
    norm_num
    omega
  by_contra! h
  have bad := (Nat.le_log2 up).mp h
  omega

abbrev LocalIntervalCode := Fin 3 × Fin 1000 × Bool

def localCode {k : ℕ} (b : SizeClasses k) (bit : Bool) : LocalIntervalCode :=
  (⟨b.1.val%3,Nat.mod_lt _ (by decide)⟩,b.2,bit)

/-- Inside a factor-four window the compressed codes preserve every separation
given by the original logarithmic palette. -/
theorem local_code_separates (A : Finset (ZMod N)) (f : ZMod N → ι) (crit : A.card^2≤3*N) :
    ∃ c : ι → LocalIntervalCode, ∀ i j, i∉largeParts A f → j∉largeParts A f →
      (∃ s : ℕ, 0<s ∧ s≤(arm A f i).card ∧ (arm A f i).card<4*s ∧
        s≤(arm A f j).card ∧ (arm A f j).card<4*s) →
      anyInterval A f i j → c i ≠ c j := by
  obtain ⟨bit,sep⟩ := small_band_cuts A f crit
  let band := armClass A f
  refine ⟨fun i => localCode (band i) (bit (band i) i),?_⟩
  rintro i j si sj ⟨s,sp,il,ih,jl,jh⟩ edge eq
  have ei := octave_range sp il ih
  have ej := octave_range sp jl jh
  have residues := congrArg (fun v : LocalIntervalCode => v.1.val) eq
  change (arm A f i).card.log2%3=(arm A f j).card.log2%3 at residues
  have exps : (band i).1=(band j).1 := Fin.ext (by change (arm A f i).card.log2=(arm A f j).card.log2; omega)
  have cols := congrArg (fun v : LocalIntervalCode => v.2.1) eq
  have same : band i=band j := Prod.ext exps cols
  have signs := congrArg (fun v : LocalIntervalCode => v.2.2) eq
  change bit (band i) i=bit (band j) j at signs
  rw [←same] at signs
  exact sep i j si sj same edge signs

#print axioms local_code_separates
end Green33GeometricCells
