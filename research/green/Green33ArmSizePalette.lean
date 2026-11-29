import Green33ArmBandSeparator

/-! The small part sizes use logarithmically many colors. There are
at most 256 parts larger than one 256th of the total mass. -/
open Finset
namespace Green33GeometricCells
open Green33IntervalBlocks
variable {N:ℕ} {ι:Type*} [DecidableEq ι]

private theorem log_mono {a b:ℕ} (le:a≤b) : a.log2≤b.log2 := by
  rcases Nat.eq_zero_or_pos a with rfl|pos
  · simp
  · exact (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le pos.ne').trans le)

abbrev SizeClasses (k:ℕ) := Fin (k.log2+1) × Fin 1000

def classOf (k n:ℕ) (bound:n≤k) : SizeClasses k :=
  (⟨n.log2,Nat.lt_succ_of_le (log_mono bound)⟩,⟨sizeBand n,sizeBand_lt _⟩)

set_option maxRecDepth 4096 in
theorem class_ratio {k u v:ℕ} {hu:u≤k} {hv:v≤k} (same:classOf k u hu=classOf k v hv)
    (up:0<u) (vp:0<v) : 1000*u≤1001*v := by
  have exponent : u.log2=v.log2 := congrArg (fun z:SizeClasses k=>z.1.val) same
  have idx : sizeBand u=sizeBand v := congrArg (fun z:SizeClasses k=>z.2.val) same
  exact same_band_ratio up vp exponent idx

def largeParts (A:Finset (ZMod N)) (label:ZMod N→ι) :=
  (A.image label).filter (fun i=>A.card<256*(arm A label i).card)

theorem large_iff (A:Finset (ZMod N)) (label:ZMod N→ι) (i:ι) :
    i∈largeParts A label ↔ A.card<256*(arm A label i).card := by
  constructor
  · exact fun h=>(mem_filter.mp h).2
  · intro hi
    obtain ⟨x,hx⟩:=card_pos.mp (show 0<(arm A label i).card by omega)
    exact mem_filter.mpr ⟨mem_image.mpr ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩,hi⟩

theorem large_count (A:Finset (ZMod N)) (label:ZMod N→ι) : (largeParts A label).card≤256 := by
  let S:=largeParts A label
  have mass : ∑ i∈S,(arm A label i).card≤A.card := by
    rw [card_eq_sum_card_image label A]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _=>Nat.zero_le _)
  have h := sum_le_sum (s:=S) (fun i hi=>Nat.succ_le_of_lt ((large_iff A label i).mp hi))
  simp only [sum_const,nsmul_eq_mul,←mul_sum] at h
  change S.card≤256
  nlinarith only [h,mass,Nat.mul_le_mul_left A.card (show 0≤S.card by omega)]

#print axioms class_ratio
#print axioms large_iff
#print axioms large_count
end Green33GeometricCells
