import HosoyaTwoDiagonalAffineGCD
import HosoyaOddIsolation
import HosoyaPrivateCharacterClasses

/-! Square classes and private odd factors at affine samples with unrelated slopes. -/
namespace Arxiv.«2211.10788».HosoyaAffineAlgebra
open Finset HosoyaSquareClasses HosoyaCharacterWindows
open scoped Classical

def localCost (T : Finset AffineSite) (u : AffineSite) (m : ℕ) :=
  2*m*∏ v∈T.erase u,pairBound u v

theorem local_cost_pos {T : Finset AffineSite} {u : AffineSite} (hu : u∈T)
    (steps : ∀ v∈T,0<v.step) {m : ℕ} (hm : 0 < m) : 0 < localCost T u m := by
  apply Nat.mul_pos (Nat.mul_pos (by decide) hm)
  exact prod_pos fun v hv => pair_bound_pos (steps u hu) (steps v (mem_of_mem_erase hv))
    (ne_of_mem_erase hv).symm

def PrivateAt (T : Finset AffineSite) (u : AffineSite) (m t : ℕ) : Prop :=
  ∃ p : ℕ,p.Prime ∧ 2<p ∧ ¬p∣m ∧ Odd ((u.value t).factorization p) ∧
    ∀ v∈T,v≠u → ¬p∣v.value t

theorem square_class_of_failure {T : Finset AffineSite} {u : AffineSite} (hu : u∈T)
    (steps : ∀ v∈T,0<v.step) {m t : ℕ} (hm : 0 < m) (bad : ¬PrivateAt T u m t) :
    (u.value t).squarefreePart∣localCost T u m := by
  let y := u.value t
  have pos := local_cost_pos hu steps hm
  rw [←Nat.prod_primeFactors_of_squarefree (Nat.squarefree_squarefreePart y)]
  apply (Nat.prod_primeFactors_dvd_iff pos.ne').mpr
  intro p hp
  obtain ⟨pr,dvd,_⟩ := Nat.mem_primeFactors.mp hp
  refine Nat.mem_primeFactors.mpr ⟨pr,?_,pos.ne'⟩
  by_contra miss
  have dm : m∣localCost T u m := (dvd_mul_left m 2).trans (dvd_mul_right ..)
  have dtwo : 2∣localCost T u m := (dvd_mul_right 2 m).trans (dvd_mul_right ..)
  have big : 2<p := lt_of_le_of_ne pr.two_le (fun e => miss (e ▸ dtwo))
  have odd : Odd (y.factorization p) := by
    have h := pr.factorization_pos_of_dvd y.squarefreePart_ne_zero dvd
    rw [Nat.squarefreePart_factorization _ pr] at h
    exact Nat.odd_iff.mpr (by omega)
  apply bad ⟨p,pr,big,(fun h => miss (h.trans dm)),odd,?_⟩
  intro v hv ne h
  have hpair := (Nat.dvd_gcd (dvd.trans (Nat.squarefreePart_dvd y)) h).trans (gcd_divides_pair_bound u v t)
  exact miss (hpair.trans ((dvd_prod_of_mem _ (mem_erase.mpr ⟨ne,hv⟩)).trans (dvd_mul_left ..)))

theorem affine_square_class_count (u : AffineSite) (step : 0<u.step) (z a r : ℕ) :
    ((Ico a (a+4*2^r)).filter (fun t => ∃ b, u.value t=z*b^2)).card≤4+(r+u.step) := by
  classical
  let idx (t : ℕ) := u.offset+u.step*t
  have mono : StrictMono idx := fun _ _ h => Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left h step) _
  apply le_trans (card_le_card_of_injOn idx (t:=(Ico (idx a) (idx a+4*2^(r+u.step))).filter
    fun n => ∃ b, u.side.value n=z*b^2) ?_ mono.injective.injOn)
    (square_class_block_bound u.side z (idx a) (r+u.step))
  intro t ht
  obtain ⟨ht,hw⟩ := mem_filter.mp ht
  obtain ⟨lo,hi⟩ := mem_Ico.mp ht
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨mono.monotone lo,?_⟩,hw⟩
  calc idx t < idx (a+4*2^r) := mono hi
       _ = idx a + (4*2^r)*u.step := by dsimp [idx];ring
       _ ≤ _ := by
         rw [pow_add,←mul_assoc 4 (2^r) (2^u.step)]
         exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n:=u.step)).le) _

theorem affine_site_exception {T : Finset AffineSite} {u : AffineSite} (hu : u∈T)
    (steps : ∀ v∈T,0<v.step) {m : ℕ} (hm : 0 < m) (a r : ℕ) :
    ((Ico a (a+4*2^r)).filter fun t => ¬PrivateAt T u m t).card ≤
      (localCost T u m).divisors.card*(4+(r+u.step)) := by
  classical
  let C (z : ℕ) := (Ico a (a+4*2^r)).filter fun t => ∃ b, u.value t=z*b^2
  have sub : ((Ico a (a+4*2^r)).filter fun t => ¬PrivateAt T u m t) ⊆
      (localCost T u m).divisors.biUnion C := by
    intro t h
    obtain ⟨ht,bad⟩ := mem_filter.mp h
    refine mem_biUnion.mpr ⟨(u.value t).squarefreePart,
      Nat.mem_divisors.mpr ⟨square_class_of_failure hu steps hm bad,(local_cost_pos hu steps hm).ne'⟩,
      mem_filter.mpr ⟨ht,squarefree_part_rep (pos_value u.side _).ne'⟩⟩
  calc _ ≤ _ := card_le_card sub
       _ ≤ ∑ z∈(localCost T u m).divisors,(C z).card := card_biUnion_le
       _ ≤ ∑ _z∈(localCost T u m).divisors,(4+(r+u.step)) :=
         sum_le_sum (fun z _ => affine_square_class_count u (steps u hu) z a r)
       _ = _ := by simp

#print axioms affine_site_exception
end Arxiv.«2211.10788».HosoyaAffineAlgebra
