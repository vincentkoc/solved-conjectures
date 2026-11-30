import FormalConjectures.Wikipedia.RudinsConjecture
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.GroupTheory.Index

/-! A uniform count from residue classes of square roots and the length of the root interval. -/
noncomputable section
open Finset
namespace RudinsConjecture.ResidueBounds

def roots (q a : ℕ) : Finset ℕ := (range q).filter (fun r => r^2 ≡ a [MOD q])

theorem root_width (N q a i : ℕ) (hi : i < N) {r : ℕ} (hr : q*i+a=r^2) :
    a.sqrt ≤ r ∧ r - a.sqrt ≤ (q*N).sqrt + 1 := by
  have low : a.sqrt ≤ r := by
    have := Nat.sqrt_le_sqrt (show a ≤ q*i+a by omega)
    simpa only [hr,Nat.sqrt_eq'] using this
  refine ⟨low,?_⟩
  have ht := Nat.lt_succ_sqrt' a
  have hu := Nat.lt_succ_sqrt' (q*N)
  have hm := Nat.mul_le_mul_left q hi.le
  have h : r < a.sqrt + (q*N).sqrt + 2 := by
    by_contra! h
    have hsq := Nat.pow_le_pow_left h 2
    nlinarith only [ht,hu,hm,hr,hsq,Nat.zero_le (a.sqrt*(q*N).sqrt)]
  omega

theorem original_upper (N a : ℕ) {q : ℕ} (hq : 0 < q) :
    Q N q a ≤ (((q*N).sqrt+1)/q+1) * (roots q a).card := by
  let r := fun i => (q*i+a).sqrt
  let code := fun i => ((r i-a.sqrt)/q,r i % q)
  let hits : Set ℕ := {i | i<N ∧ IsSquare (q*i+a)}
  let boxes := (range (((q*N).sqrt+1)/q+1)) ×ˢ (roots q a)
  have sq {i} (h : i ∈ hits) : q*i+a=(r i)^2 := by
    obtain ⟨_,w,hw⟩ := h
    simp only [r,hw,Nat.sqrt_eq,sq]
  have width {i} (h : i ∈ hits) := root_width N q a i h.1 (sq h)
  have into (i) (h : i ∈ hits) : code i ∈ (boxes : Set (ℕ × ℕ)) := by
    change ((r i-a.sqrt)/q,r i%q) ∈ (range (((q*N).sqrt+1)/q+1)) ×ˢ (roots q a)
    apply Finset.mk_mem_product
    · exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (width h).2))
    · refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq),?_⟩
      calc
        (r i % q)^2 ≡ (r i)^2 [MOD q] := (Nat.mod_modEq _ _).pow _
        _ ≡ a [MOD q] := by rw [←sq h]; exact Nat.modEq_iff_dvd.mpr (by push_cast; exact ⟨-(i:ℤ),by ring⟩)
  have inj : Set.InjOn code hits := by
    intro i hi j hj e
    have d : (r i-a.sqrt)/q=(r j-a.sqrt)/q := congrArg Prod.fst e
    have m : r i ≡ r j [MOD q] := congrArg Prod.snd e
    have same : (r i-a.sqrt)%q = (r j-a.sqrt)%q := Nat.ModEq.sub_right (width hi).1 (width hj).1 m
    have off : r i-a.sqrt = r j-a.sqrt := by
      rw [←Nat.mod_add_div (r i-a.sqrt) q,same,d,Nat.mod_add_div]
    have roots_eq : r i=r j := by have := (width hi).1; have := (width hj).1; omega
    have eqn := (sq hi).trans ((congrArg (fun n : ℕ => n^2) roots_eq).trans (sq hj).symm)
    exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_right_cancel eqn)
  have bound := Set.ncard_le_ncard_of_injOn code into inj boxes.finite_toSet
  simpa [hits,boxes,Finset.card_product] using bound

#print axioms RudinsConjecture.ResidueBounds.root_width
#print axioms RudinsConjecture.ResidueBounds.original_upper
end RudinsConjecture.ResidueBounds
end

/-! Local square-root multiplicities for primitive arithmetic progressions. -/
noncomputable section
open Finset
namespace RudinsConjecture.ResidueBounds

theorem roots_mul_le {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (cop : m.Coprime n) (a : ℕ) :
    (roots (m*n) a).card ≤ (roots m a).card * (roots n a).card := by
  rw [←Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun x => (x%m,x%n))
  · intro x hx
    have hx' := (mem_filter.mp hx).2
    apply Finset.mk_mem_product
    · exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm),
        ((Nat.mod_modEq x m).pow 2).trans ((Nat.modEq_and_modEq_iff_modEq_mul cop).mpr hx').1⟩
    · exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hn),
        ((Nat.mod_modEq x n).pow 2).trans ((Nat.modEq_and_modEq_iff_modEq_mul cop).mpr hx').2⟩
  · intro x hx y hy h
    have e := (Nat.modEq_and_modEq_iff_modEq_mul cop).mp (show x ≡ y [MOD m] ∧ x ≡ y [MOD n]
      from ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩)
    change x%(m*n)=y%(m*n) at e
    simpa only [Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hx).1),
      Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hy).1)] using e

theorem roots_le_kernel {q a : ℕ} (hq : 0<q) (ha : a.Coprime q) :
    (roots q a).card ≤ Nat.card (powMonoidHom (α:=(ZMod q)ˣ) 2).ker := by
  classical
  let : NeZero q := ⟨hq.ne'⟩
  let G := (ZMod q)ˣ
  let f : G →* G := powMonoidHom 2
  by_cases ne : (roots q a).Nonempty
  · let lift (r : ↥(roots q a)) : G := ZMod.unitOfCoprime r.1 (by
      have eqn := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (mem_filter.mp r.2).2
      rw [Nat.cast_pow] at eqn
      apply (ZMod.isUnit_iff_coprime _ _).mp
      exact (isUnit_pow_iff (by decide : 2≠0)).mp (eqn ▸ (ZMod.isUnit_iff_coprime a q).mpr ha))
    have eql (r : ↥(roots q a)) : f (lift r)=ZMod.unitOfCoprime a ha := by
      apply Units.ext
      change (r.val:ZMod q)^2=(a:ZMod q)
      rw [←Nat.cast_pow]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (mem_filter.mp r.2).2
    let base : ↥(roots q a) := ⟨ne.choose,ne.choose_spec⟩
    let embed (r : ↥(roots q a)) : f.ker := ⟨lift r / lift base,by
      change f (lift r / lift base)=1
      rw [map_div,eql,eql,div_self']⟩
    have inject : Function.Injective embed := by
      intro x y h
      have g : lift x / lift base = lift y / lift base := congrArg Subtype.val h
      have e : (x.val:ZMod q) = y.val := congrArg Units.val (div_left_inj.mp g)
      apply Subtype.ext
      simpa only [ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp x.2).1),
        ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp y.2).1)] using congrArg ZMod.val e
    simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using Nat.card_le_card_of_injective embed inject
  · simp [Finset.not_nonempty_iff_eq_empty.mp ne]

theorem odd_prime_power {p a : ℕ} (hp : p.Prime) (odd : p≠2) (k : ℕ) (ha : a.Coprime (p^k)) :
    (roots (p^k) a).card ≤ 2 := by
  let q := p^k
  let : NeZero q := ⟨pow_ne_zero _ hp.ne_zero⟩
  let : IsCyclic (ZMod q)ˣ := ZMod.isCyclic_units_of_prime_pow p hp odd k
  apply (roots_le_kernel (pow_pos hp.pos k) ha).trans
  have eqn : Nat.card (powMonoidHom (α:=(ZMod q)ˣ) 2).ker =
      (Finset.univ.filter (fun x : (ZMod q)ˣ => x^2=1)).card := by
    rw [Nat.card_eq_fintype_card]
    apply Fintype.card_of_subtype
    simp [MonoidHom.mem_ker]
  exact eqn.trans_le (IsCyclic.card_pow_eq_one_le (by decide : 0<2))

#print axioms RudinsConjecture.ResidueBounds.roots_mul_le
#print axioms RudinsConjecture.ResidueBounds.roots_le_kernel
#print axioms RudinsConjecture.ResidueBounds.odd_prime_power
end RudinsConjecture.ResidueBounds
end

/-! Bounding primitive roots modulo a power of two using the multiplicative order of five. -/
noncomputable section
open Finset
namespace RudinsConjecture.ResidueBounds

theorem kernel_order_le {G : Type*} [CommGroup G] [Finite G] (f : G →* G) (g : G) :
    Nat.card f.ker * orderOf (f g) ≤ Nat.card G := by
  let w : f.range := ⟨f g,⟨g,rfl⟩⟩
  have le : orderOf (f g) ≤ Nat.card f.range := by
    change orderOf (w:G) ≤ _
    rw [Subgroup.orderOf_coe]
    exact Nat.le_of_dvd Nat.card_pos (orderOf_dvd_natCard w)
  simpa only [←Subgroup.index_ker,f.ker.card_mul_index] using
    Nat.mul_le_mul_left (Nat.card f.ker) le

set_option maxHeartbeats 1200000 in
theorem dyadic_large {a : ℕ} (k : ℕ) (ha : a.Coprime (2^(k+3))) :
    (roots (2^(k+3)) a).card ≤ 4 := by
  let q := 2^(k+3)
  let : NeZero q := ⟨pow_ne_zero _ (by decide : (2:ℕ)≠0)⟩
  let five : (ZMod q)ˣ := ZMod.unitOfCoprime 5 (Nat.Coprime.pow_right _ (by decide : Nat.Coprime 5 2))
  have order : orderOf five = 2^(k+1) := by
    rw [←orderOf_units]
    exact ZMod.orderOf_five (k+1)
  have H2 : 2 ∣ orderOf five := by rw [order,pow_succ]; exact dvd_mul_left _ _
  have square : orderOf (five^2) = 2^k := by
    rw [orderOf_pow_of_dvd (by decide : 2≠0) H2,order,pow_succ,Nat.mul_div_cancel _ (by decide : 0<2)]
  have card : Nat.card (ZMod q)ˣ = 4*2^k := by
    rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]
    change (2^((k+2)+1)).totient = _
    rw [Nat.totient_prime_pow_succ Nat.prime_two]
    simp only [Nat.reduceSub,mul_one,pow_succ];ring
  apply (roots_le_kernel (q:=2^(k+3)) (by positivity) ha).trans
  have bound := kernel_order_le (powMonoidHom 2) five
  change Nat.card (powMonoidHom (α:=(ZMod q)ˣ) 2).ker * orderOf (five^2) ≤ _ at bound
  rw [square,card] at bound
  exact Nat.le_of_mul_le_mul_right bound (by positivity : 0<2^k)

theorem dyadic_totient {a : ℕ} {k : ℕ} (ha : a.Coprime (2^k)) :
    (roots (2^k) a).card ≤ (2^k).totient := by
  have hn : 0<2^k := by positivity
  apply (roots_le_kernel hn ha).trans
  have := Nat.card_le_card_of_injective (fun x : (powMonoidHom (α:=(ZMod (2^k))ˣ) 2).ker => x.1)
    Subtype.val_injective
  simpa only [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient] using this

#print axioms RudinsConjecture.ResidueBounds.kernel_order_le
#print axioms RudinsConjecture.ResidueBounds.dyadic_large
#print axioms RudinsConjecture.ResidueBounds.dyadic_totient
end RudinsConjecture.ResidueBounds
end
