import Erdos722RefinementBlockCounts
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorial.Basic

/-! # Point relabellings have subexponential cost in the number of master blocks -/
namespace Erdos722.RefinementPacking
open Finset Filter Real
open scoped Topology

theorem pair_cover [Fintype V] [DecidableEq V] {M : Finset (Finset V)} {t m : ℕ} (h : M.IsBlockDesign t m)
    (ht : 2≤t) (top : t≤Fintype.card V) : (Fintype.card V).choose 2 ≤ M.card*m.choose 2 := by
  have sub : (univ : Finset V).powersetCard 2 ⊆ M.biUnion (fun P => P.powersetCard 2) := by
    intro S hs
    have card := (mem_powersetCard.mp hs).2
    obtain ⟨T,st,_,hT⟩ := exists_subsuperset_card_eq (subset_univ S) (card ▸ ht)
      (by simpa only [card_univ] using top)
    obtain ⟨P,⟨hp,tp⟩,_⟩ := h.2 T hT
    exact mem_biUnion.mpr ⟨P,hp,mem_powersetCard.mpr ⟨st.trans tp,card⟩⟩
  calc _ = ((univ : Finset V).powersetCard 2).card := by simp
       _ ≤ _ := card_le_card sub
       _ ≤ ∑ P∈M,(P.powersetCard 2).card := card_biUnion_le
       _ = _ := by
         have eq : ∀ P∈M,(P.powersetCard 2).card=m.choose 2 := fun P hp => by rw [card_powersetCard,h.1 P hp]
         simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using sum_congr (s₁:=M) rfl eq

private theorem pair_quadratic {v C j : ℕ} (big : 2≤v) (count : v.choose 2≤j*C) :
    (v:ℝ)^2≤4*(C:ℝ)*j := by
  have id : 2*v.choose 2=(v-1)*v := by
    change Nat.factorial 2*_=_
    rw [←Nat.descFactorial_eq_factorial_mul_choose]
    simp [Nat.descFactorial_succ]
  have h : (v-1)*v≤2*(j*C) := id ▸ Nat.mul_le_mul_left 2 count
  have x : ((v:ℝ)-1)*v≤2*(j*C:ℝ) := by
    have a : (((v-1:ℕ):ℝ))*v≤2*(j*C:ℝ) := by exact_mod_cast h
    simpa [Nat.cast_sub (show 1≤v by omega)] using a
  have large : 2≤(v:ℝ) := by exact_mod_cast big
  nlinarith only [x,mul_nonneg (sub_nonneg.mpr large) (Nat.cast_nonneg v)]

theorem factorial_negligible (C : ℕ) {δ : ℝ} (dpos : 0<δ) :
    ∀ᶠ v : ℕ in atTop, ∀ j : ℕ,v.choose 2≤j*C → (v.factorial:ℝ)≤exp (δ*j) := by
  have limit : Tendsto (fun v : ℕ => log v/(v:ℝ)) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  let a := δ/(4*(C+1:ℝ))
  have zero : 0<a := by dsimp [a];positivity
  filter_upwards [limit.eventually_lt_const zero,eventually_ge_atTop 2] with v lt big j count
  have vp : 0<(v:ℝ) := by exact_mod_cast (show 0<v by omega)
  have logbound := (div_lt_iff₀ vp).mp lt
  have sq := pair_quadratic big count
  have quad : (v:ℝ)^2 ≤ 4*(C+1:ℝ)*j := by nlinarith only [sq,(Nat.cast_nonneg j : 0≤(j:ℝ))]
  have cancel : a*(4*(C+1:ℝ))=δ := by dsimp [a];field_simp
  have key : (v:ℝ)*log v ≤ δ*j := by
    nlinarith only [mul_le_mul_of_nonneg_left quad zero.le,mul_le_mul_of_nonneg_left logbound.le vp.le,
      congrArg (fun x : ℝ => x*(j:ℝ)) cancel]
  have f : (v.factorial:ℝ)≤(v:ℝ)^v := by exact_mod_cast Nat.factorial_le_pow v
  calc _ ≤ _ := f
       _ = exp ((v:ℝ)*log v) := by rw [exp_nat_mul,exp_log vp]
       _ ≤ _ := exp_le_exp.mpr key

#print axioms pair_cover
#print axioms factorial_negligible
end Erdos722.RefinementPacking
