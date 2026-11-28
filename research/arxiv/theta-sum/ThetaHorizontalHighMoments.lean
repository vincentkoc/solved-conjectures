import ThetaReciprocalTupleEnergy
import ThetaHorizontalLiftEnergy

/-! Even Fourier moments of the horizontal wave and their exact reciprocal energy. -/
namespace Arxiv.«2501.03234».ThetaHorizontalHighMoments
open Finset ThetaHorizontalFourthMoment ThetaHorizontalCollisions ThetaHorizontalLiftEnergy
open ThetaReciprocalTupleEnergy ThetaHorizontalBlockMoment ThetaHorizontalUnitWave
noncomputable section
variable {L : ℕ} [NeZero L]

def raw (L j : ℕ) {k : ℕ} (x : Fin k → ℕ) := ∑ i,freq L j (x i)

theorem power (s : Finset ℕ) (j k : ℕ) (t : ZMod L) :
    wave s j t^k=∑ z : ZMod L,((fibre (tuples s) (@raw L j k) z).card:ℂ)*ZMod.stdAddChar (z*t) := by
  let v := @raw L j k
  let A := (tuples s:Finset (Fin k → ℕ))
  have hp (x : Fin k → ℕ) (I : Finset (Fin k)) :
      (∏ i∈I,ZMod.stdAddChar ((freq L j (x i):ZMod L)*t))=
        ZMod.stdAddChar (((∑ i∈I,freq L j (x i):ℕ):ZMod L)*t) := by
    induction I using Finset.induction_on with
    | empty => simp
    | @insert a I ha ih => rw [prod_insert ha,sum_insert ha,ih,Nat.cast_add,add_mul,AddChar.map_add_eq_mul]
  have H := prod_univ_sum (ι:=Fin k) (fun _ => s) (fun _ d => ZMod.stdAddChar ((freq L j d:ZMod L)*t))
  change (∏ _i : Fin k,wave s j t)=_ at H
  simp only [prod_const,card_univ,Fintype.card_fin] at H
  simp_rw [hp] at H
  change wave s j t^k=∑ x∈A,ZMod.stdAddChar ((v x:ZMod L)*t) at H
  rw [H,←sum_fiberwise_of_maps_to (t:=univ) (g:=fun x => (v x:ZMod L)) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro z _
  rw [show ((fibre A v z).card:ℂ)*ZMod.stdAddChar (z*t)=
    ∑ _x∈fibre A v z,ZMod.stdAddChar (z*t) by simp]
  exact sum_congr rfl (fun x hx => by rw [(mem_filter.mp hx).2])

theorem moment {s : Finset ℕ} {j k K : ℕ} (hK : ∀ x∈tuples s,raw L j (k:=k) x/L<K) :
    (∑ t : ZMod L,‖wave s j t‖^(2*k))≤(L:ℝ)*K*(exactPairs (tuples s) (@raw L j k)).card := by
  let A := (tuples s:Finset (Fin k → ℕ))
  let v := @raw L j k
  have H := ThetaReciprocalFibers.integer_parseval (q:=L) (fun z => ((fibre A v z).card:ℤ))
  simp only [Int.cast_natCast] at H
  change (∑ t : ZMod L,‖∑ z : ZMod L,((fibre A v z).card:ℂ)*ZMod.stdAddChar (z*t)‖^2)=_ at H
  dsimp only [A,v] at H
  simp_rw [←power s j k,norm_pow,←pow_mul] at H
  rw [Nat.mul_comm 2 k,H,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact_mod_cast cyclic_le hK

theorem energy {s : Finset ℕ} {j N k : ℕ} (hj : 0<j) (hs : s⊆Ioc 0 N) (hd : ∀ d∈s,4*d∣L) :
    (exactPairs (tuples s) (@raw L j k)).card≤divisorMax (N^k)^(2*k)*N^k := by
  let σ : Fin k ⊕ Fin k → ℤ := Sum.elim (fun _ => 1) (fun _ => -1)
  let E := exactPairs (tuples s) (@raw L j k)
  let f (ab : (Fin k → ℕ)×(Fin k → ℕ)) := Sum.elim ab.1 ab.2
  have coeff (x : Fin k → ℕ) (hx : x∈tuples s) :
      ((raw L j x:ℕ):ℚ)=((j:ℚ)*L/4)*∑ i,(1:ℚ)/(x i:ℚ) := by
    rw [raw,Nat.cast_sum,mul_sum]
    apply sum_congr rfl
    intro i _
    have hx' := Fintype.mem_piFinset.mp hx i
    have hp : (x i:ℚ)≠0 := by exact_mod_cast (mem_Ioc.mp (hs hx')).1.ne'
    have hh : (freq L j (x i):ℚ)*(4*(x i:ℚ))=j*L := by exact_mod_cast clear (j:=j) (hd _ hx')
    field_simp
    linear_combination hh
  have maps (ab) (hab : ab∈E) : f ab∈relations s σ := by
    obtain ⟨hab,he⟩ := mem_filter.mp hab
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    apply mem_filter.mpr
    refine ⟨Fintype.mem_piFinset.mpr (fun q => ?_),?_⟩
    · cases q with
      | inl i => exact Fintype.mem_piFinset.mp ha i
      | inr i => exact Fintype.mem_piFinset.mp hb i
    · have hk' : (j:ℚ)*L/4≠0 := by have := NeZero.pos L;positivity
      have hh := (coeff ab.1 ha).symm.trans ((congrArg ((↑):ℕ → ℚ) he).trans (coeff ab.2 hb))
      have eq := mul_left_cancel₀ hk' hh
      simp only [Fintype.sum_sum_type,σ,f,Sum.elim_inl,Sum.elim_inr,Int.cast_one,Int.cast_neg,neg_div,sum_neg_distrib]
      linarith only [eq]
  have hcard := card_le_card_of_injOn f maps (by
    intro a _ b _ h
    exact Prod.ext (funext fun i => congrFun h (Sum.inl i)) (funext fun i => congrFun h (Sum.inr i)))
  apply hcard.trans (ThetaReciprocalTupleEnergy.card _ hs _)
  · simp;omega
  · intro i;cases i <;> simp [σ]

#print axioms moment
#print axioms energy
end
end Arxiv.«2501.03234».ThetaHorizontalHighMoments
