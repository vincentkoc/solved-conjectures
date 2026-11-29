import HosoyaPrimeInputOrbitPolynomials
import CunninghamPrivateFactorDensity

/-! Simultaneous lower normal order for the private prime divisors that
also miss a chosen Hosoya value. Each site may use its own moving offset. -/
namespace Arxiv.«2211.10788».PolynomialEscape.PrimeInputs
open Finset Filter Asymptotics CunninghamChain CunninghamChain.PrivateFactors Topology
open scoped Classical
noncomputable section

private theorem first_moment_union {α β : Type*} (P : Finset α) (I : Finset β)
    (v : α→β→ℕ) (t : ℝ) (V : ℝ) (moment : ∀ i∈I,∑ p∈P,(v p i:ℝ)≤V) :
    (((P.filter fun p => ∃ i∈I,t<(v p i:ℝ)).card):ℝ)*t ≤ I.card*V := by
  let B := P.filter fun p => ∃ i∈I,t<(v p i:ℝ)
  calc
    _ = ∑ _p∈B,t := by simp [B]
    _ ≤ ∑ p∈B,∑ i∈I,(v p i:ℝ) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨i,hi,lt⟩ := (mem_filter.mp hp).2
      exact lt.le.trans (single_le_sum (f:=fun j => (v p j:ℝ)) (fun _ _ => by positivity) hi)
    _ ≤ ∑ p∈P,∑ i∈I,(v p i:ℝ) := sum_le_sum_of_subset_of_nonneg (filter_subset ..)
      (fun _ _ _ => sum_nonneg fun _ _ => by positivity)
    _ = ∑ i∈I,∑ p∈P,(v p i:ℝ) := sum_comm
    _ ≤ ∑ _i∈I,V := sum_le_sum moment
    _ = _ := by simp

def losses (x H d : ℕ) (offset : Bool→ℕ→ℕ) (t : ℝ) :=
  x.primesLE.filter fun p => ∃ b : Bool, ∃ i∈Icc 1 H,
    t<((sharedPrimes (orbitPolynomial b i) (offset b i) d p).card:ℝ)

private theorem loss_density_of_bv (bv : PrimeSeedSieve.BombieriVinogradov) (d : ℕ) (dp : 0<d)
    (H : ℕ→ℕ) (slow : (fun x => (H x:ℝ)) =o[atTop] loglogN)
    (R : ℕ→Bool→ℕ→ℕ) (δ : ℝ) (de : 0<δ) :
    Tendsto (fun x => ((losses x (H x) d (R x) (δ*loglogN x)).card:ℝ)/x.primeCounting)
      atTop (𝓝 0) := by
  obtain ⟨C,cp,all⟩ := orbit_mean_of_bv bv d dp H slow
  have lim : Tendsto (fun x => (2*C/δ)*((H x:ℝ)/loglogN x)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x:=2*C/δ)).mul slow.tendsto_div_nhds_zero
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ lim
  filter_upwards [all,loglog_top.eventually_ge_atTop 1,eventually_ge_atTop 2] with x bound hl hx
  let I := (univ : Finset Bool) ×ˢ Icc 1 (H x)
  let v (p : ℕ) (i : Bool×ℕ) := (sharedPrimes (orbitPolynomial i.1 i.2) (R x i.1 i.2) d p).card
  have le := first_moment_union x.primesLE I v (δ*loglogN x) (C*x.primeCounting) (by
    intro i hi
    exact bound i.1 i.2 _ (mem_Icc.mp (mem_product.mp hi).2).2)
  have eq : losses x (H x) d (R x) (δ*loglogN x) =
      x.primesLE.filter fun p => ∃ i∈I,δ*loglogN x<(v p i:ℝ) := by
    ext p
    simp [losses,I,v,Prod.exists, and_assoc]
  have card : I.card=2*H x := by simp [I,Nat.card_Icc]
  rw [←eq,card] at le
  have pp : 0<(x.primeCounting:ℝ) := by
    exact_mod_cast (Nat.pos_of_ne_zero fun h => by have := Nat.primeCounting_eq_zero_iff.mp h;omega)
  have lp : 0<loglogN x := by linarith
  apply (div_le_iff₀ pp).mpr
  field_simp [de.ne',lp.ne']
  push_cast at le
  nlinarith only [le]

def survivorDeficit (x H d : ℕ) (offset : Bool→ℕ→ℕ) (threshold : ℝ) :=
  x.primesLE.filter fun p => ∃ b : Bool, ∃ i∈Icc 1 H,
    ((surviving p H b i (offset b i) d).card:ℝ)<threshold

theorem surviving_density_of_bv (bv : PrimeSeedSieve.BombieriVinogradov) (d : ℕ) (dp : 0<d)
    (H : ℕ→ℕ) (slow : (fun x => (H x:ℝ)) =o[atTop] loglogN)
    (R : ℕ→Bool→ℕ→ℕ) (ε : ℝ) (ep : 0<ε) :
    Tendsto (fun x => ((survivorDeficit x (H x) d (R x) ((1-ε)*loglogN x)).card:ℝ)/x.primeCounting)
      atTop (𝓝 0) := by
  let δ := ε/2
  have de : 0<δ := by dsimp [δ];positivity
  have lim := (private_factor_density_of_bv bv H slow δ de).add (loss_density_of_bv bv d dp H slow R δ de)
  rw [zero_add] at lim
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ lim
  apply Eventually.of_forall
  intro x
  let A := CunninghamChain.PrivateFactors.deficient x (H x) ((1-δ)*loglogN x)
  let B := losses x (H x) d (R x) (δ*loglogN x)
  have sub : survivorDeficit x (H x) d (R x) ((1-ε)*loglogN x) ⊆ A ∪ B := by
    intro p hp
    simp only [survivorDeficit,mem_filter] at hp
    obtain ⟨px,b,i,hi,low⟩ := hp
    by_cases bad : ((privatePrimes p (H x) b i).card:ℝ)<(1-δ)*loglogN x
    · apply mem_union_left
      simpa only [A,CunninghamChain.PrivateFactors.deficient,mem_filter] using And.intro px
        (show ∃ c : Bool, ∃ j∈Icc 1 (H x), ((privatePrimes p (H x) c j).card:ℝ)<_ from ⟨b,i,hi,bad⟩)
    apply mem_union_right _
    simp only [B,losses,mem_filter]
    refine ⟨px,b,i,hi,?_⟩
    have part := Nat.cast_le (α:=ℝ).mpr (private_le_surviving_add_shared (Nat.prime_of_mem_primesLE px)
      (H x) b i (R x b i) d)
    push_cast at part
    dsimp [δ] at *
    linarith
  have c : ((survivorDeficit x (H x) d (R x) ((1-ε)*loglogN x)).card:ℝ) ≤ (A.card:ℝ)+B.card :=
    by exact_mod_cast (card_le_card sub).trans (card_union_le ..)
  simpa only [add_div] using div_le_div_of_nonneg_right c (Nat.cast_nonneg (α:=ℝ) x.primeCounting)

#print axioms surviving_density_of_bv
end
end Arxiv.«2211.10788».PolynomialEscape.PrimeInputs
