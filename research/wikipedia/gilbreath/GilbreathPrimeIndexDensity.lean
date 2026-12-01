import GilbreathAutomaticRuns

/-! Translating prime density by value into natural density along successive prime indices. -/
open Filter Finset
open scoped Topology
namespace Gilbreath.ColumnResidues

/-- Natural prime density of the class three modulo four, with an inclusive value cutoff. -/
def QuarterDensity : Prop :=
  Tendsto (fun X : ℕ => (((Nat.primesLE X).filter (fun p => p%4=3)).card : ℝ)/X.primeCounting)
    atTop (𝓝 (1/2 : ℝ))

noncomputable def primeClass (i : ℕ) : ZMod 2 := if Nat.nth Nat.Prime i % 4=3 then 1 else 0

private theorem mass_initial (N : ℕ) :
    mass primeClass N=(((Nat.primesLE (Nat.nth Nat.Prime N-1)).filter (fun p => p%4=3)).card : ℝ) := by
  classical
  let nth := Nat.nth Nat.Prime
  have pN : 2 ≤ nth N := (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime N).two_le
  let A := (range N).filter (fun i => nth i % 4=3)
  have im : A.image nth=(Nat.primesLE (nth N-1)).filter (fun p => p%4=3) := by
    ext p
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      obtain ⟨hm,hp⟩ := mem_filter.mp hi
      have lt : nth i < nth N := Nat.nth_strictMono Nat.infinite_setOfPred_prime (mem_range.mp hm)
      exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega,
        Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i⟩,hp⟩
    · intro hp
      obtain ⟨hh,cl⟩ := mem_filter.mp hp
      obtain ⟨le,prime⟩ := Nat.mem_primesLE.mp hh
      have lt : p < nth N := by omega
      have rep : nth (Nat.count Nat.Prime p)=p := Nat.nth_count prime
      have ilt := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).lt_iff_lt.mp
        (show nth (Nat.count Nat.Prime p)<nth N by rwa [rep])
      have class_eq : nth (Nat.count Nat.Prime p)%4=3 := by rwa [rep]
      exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_range.mpr ilt,class_eq⟩,rep⟩
  change mass primeClass N=(((Nat.primesLE (nth N-1)).filter (fun p => p%4=3)).card : ℝ)
  rw [← im,Finset.card_image_of_injective _ (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective]
  unfold mass A
  simp only [primeClass]
  simp [nth,Finset.sum_boole]

theorem mass_prime_limit (h : QuarterDensity) :
    Tendsto (fun n : ℕ => mass primeClass n/n) atTop (𝓝 (1/2 : ℝ)) := by
  have grow : Tendsto (fun n : ℕ => Nat.nth Nat.Prime n-1) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro n
    change n ≤ Nat.nth Nat.Prime n-1
    have := Nat.add_two_le_nth_prime n
    omega
  apply (h.comp grow).congr'
  filter_upwards with n
  change (((Nat.primesLE _).filter (fun p => p%4=3)).card : ℝ)/_ = _
  rw [mass_initial,Nat.primeCounting_sub_one,Nat.primeCounting'_nth_eq]

theorem mass_shift_limit (x : Stream) {δ : ℝ} (j : ℕ)
    (h : Tendsto (fun N : ℕ => mass x N/N) atTop (𝓝 δ)) :
    Tendsto (fun N : ℕ => mass (fun i => x (i+j)) N/N) atTop (𝓝 δ) := by
  have hr := (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_div_atTop_nhds_zero_nat (j : ℝ))
  rw [add_zero] at hr
  have lim := ((h.comp (tendsto_add_atTop_nat j)).mul hr).sub
    (tendsto_const_div_atTop_nhds_zero_nat (mass x j))
  rw [mul_one,sub_zero] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  have e : mass x (N+j)=mass x j+mass (fun i => x (i+j)) N := by
    unfold mass
    rw [Nat.add_comm N j,sum_range_add]
    simp only [Nat.add_comm j]
  change mass x (N+j)/((N+j : ℕ) : ℝ)*(1+(j : ℝ)/N)-mass x j/N=_
  rw [e,Nat.cast_add]
  field_simp
  ring

private theorem bit_eq (n : ℕ) : primeBits n=primeClass (n+1) := by
  unfold primeBits primeClass
  have prime : (Nat.nth Nat.Prime (n+1)).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have gt : 2 < Nat.nth Nat.Prime (n+1) := by have := Nat.add_two_le_nth_prime (n+1); omega
  obtain ⟨i,hi⟩ := prime.odd_of_ne_two gt.ne'
  split_ifs with h
  · exact (ZMod.natCast_eq_natCast_iff' _ 1 2).mpr (by omega)
  · exact (ZMod.natCast_eq_natCast_iff' _ 0 2).mpr (by omega)

theorem tail_density (h : QuarterDensity) (j : ℕ) :
    Tendsto (fun N : ℕ => mass (fun i => primeBits (i+j)) N/N) atTop (𝓝 (1/2 : ℝ)) := by
  simpa only [bit_eq,Nat.add_assoc] using mass_shift_limit primeClass (j+1) (mass_prime_limit h)

#print axioms Gilbreath.ColumnResidues.mass_prime_limit
#print axioms Gilbreath.ColumnResidues.tail_density
end Gilbreath.ColumnResidues
