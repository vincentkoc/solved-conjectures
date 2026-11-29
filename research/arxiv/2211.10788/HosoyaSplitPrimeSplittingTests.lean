import HosoyaSplitRadicalSplittingData
import HosoyaSplitPrimeIndices

/-! Finite-field meaning of complete splitting in each mixed conductor test. -/

namespace Arxiv.«2211.10788».HosoyaSplitDensity
open Polynomial QuinticTests Erdos478 Erdos478.FrobeniusCounts Erdos478.CollisionLaw
noncomputable section

def cutoff (n i : ℕ) := max (max n 11) (Finset.univ.sup (fun t : Fin 4 =>
  let f := tests ℤ n i t
  (f.resultant f.derivative).natAbs))

private theorem full_roots_iff {p : ℕ} [Fact p.Prime] {f : ℤ[X]} (good : Good f)
    (large : (f.resultant f.derivative).natAbs<p) :
    primeRoots f p=f.natDegree ↔ (f.map (Int.castRingHom (ZMod p))).Splits := by
  classical
  let F := f.map (Int.castRingHom (ZMod p))
  have sep := GapFamilies.separable_mod_above_resultant f good.2.1.ne' good.2.2 large
  let e : RootPairs.solutions f (ZMod p) ≃ F.roots.toFinset :=
    Equiv.subtypeEquivRight fun x => by simp [F,mem_roots (good.1.map _).ne_zero,IsRoot,eval_map]
  change Nat.card _=f.natDegree ↔ F.Splits
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe,Multiset.toFinset_card_of_nodup (nodup_roots sep),
    splits_iff_card_roots,good.1.natDegree_map]

theorem test_prime_roots_iff {p n i : ℕ} [Fact p.Prime] (hn : 0<n) (hi : 0 < i)
    (large : cutoff n i<p) : (∀ t, primeRoots (tests ℤ n i t) p=(tests ℤ n i t).natDegree) ↔
      ∀ t, (tests (ZMod p) n i t).Splits := by
  apply forall_congr'
  intro t
  rw [←tests_map (Int.castRingHom (ZMod p)) n i t]
  apply full_roots_iff (tests_good hn hi t)
  apply lt_of_le_of_lt _ large
  exact (Finset.le_sup (f:=fun t : Fin 4 =>
    ((tests ℤ n i t).resultant (tests ℤ n i t).derivative).natAbs) (Finset.mem_univ t)).trans (le_max_right _ _)

theorem tests_in_split_group {p i j : ℕ} [Fact p.Prime] (hi : 0 < i) (hj : 0 < j)
    (L : Logs p) (large : cutoff (i*j) i<p) :
    (∀ t, primeRoots (tests ℤ (i*j) i t) p=(tests ℤ (i*j) i t).natDegree) ↔
      i*j ∣ (p-1).gcd L.a ∧ i ∣ (p-1).gcd L.b := by
  let n := i*j
  have hn : 0<n := Nat.mul_pos hi hj
  have np : n<p := (le_max_left n 11).trans_lt ((le_max_left _ _).trans_lt large)
  have large' : 11<p := (le_max_right n 11).trans_lt ((le_max_left _ _).trans_lt large)
  have num {a : ℕ} (ha : 0<a) (h : a<p) : (a:ZMod p)≠0 :=
    fun e => Nat.not_dvd_of_pos_of_lt ha h ((ZMod.natCast_eq_zero_iff ..).mp e)
  have two : (2:ZMod p)≠0 := by exact_mod_cast num (a:=2) (by decide) (by omega)
  have el : (11:ZMod p)≠0 := by exact_mod_cast num (a:=11) (by decide) large'
  let : NeZero (n:ZMod p) := ⟨num hn np⟩
  have sn : n=j*i := Nat.mul_comm i j
  rw [test_prime_roots_iff hn hi large]
  constructor
  · intro sp
    have cz : (cyclotomic n (ZMod p)).Splits := sp 0
    obtain ⟨z,hz⟩ := cz.exists_eval_eq_zero (degree_ne_of_natDegree_ne (by
      rw [natDegree_cyclotomic]; exact (Nat.totient_pos.mpr hn).ne'))
    have prim : IsPrimitiveRoot z n := isRoot_cyclotomic_iff.mp hz
    let u := Units.mk0 z (prim.ne_zero hn.ne')
    have nd : n∣p-1 := by
      rw [prim.eq_orderOf,←show (u:ZMod p)=z from rfl,orderOf_units]
      exact ZMod.orderOf_units_dvd_card_sub_one u
    have id : i∣p-1 := dvd_trans (dvd_mul_right i j) nd
    have x := (toric_split_iff two el L.sq hn prim false).mp (sp 2)
    have y := (toric_split_iff two el L.sq hi (prim.pow hn sn) true).mp (sp 3)
    rw [←L.src] at x
    rw [←L.tgt] at y
    exact ⟨Nat.dvd_gcd nd ((L.power_test hn nd L.a).mp x),Nat.dvd_gcd id ((L.power_test hi id L.b).mp y)⟩
  · rintro ⟨u,v⟩
    have nd := dvd_trans u (Nat.gcd_dvd_left _ _)
    have id := dvd_trans v (Nat.gcd_dvd_left _ _)
    obtain ⟨h,hh⟩ := nd
    have ord : orderOf (L.g:ZMod p)=h*n := L.order.trans (hh.trans (Nat.mul_comm n h))
    have pg := IsPrimitiveRoot.orderOf (L.g:ZMod p)
    have prim := pg.pow (by rw [L.order]; exact Nat.sub_pos_of_lt (by omega)) ord
    intro t
    fin_cases t
    · change (cyclotomic n (ZMod p)).Splits
      have all : (X^n-1 : (ZMod p)[X]).Splits := by
        simpa only [map_one] using X_pow_sub_C_splits_of_isPrimitiveRoot prim (one_pow n : (1:ZMod p)^n=1)
      exact all.of_dvd (by simpa only [map_one] using (monic_X_pow_sub_C (1:ZMod p) hn.ne').ne_zero)
        (cyclotomic.dvd_X_pow_sub_one n _)
    · change (X^2-C (5:ZMod p)).Splits
      have eq : X^2-C (5:ZMod p)=(X-C L.s)*(X-C (-L.s)) := by rw [←L.sq,map_pow,map_neg]; ring
      rw [eq]; exact (Splits.X_sub_C _).mul (Splits.X_sub_C _)
    · apply (toric_split_iff two el L.sq hn prim false).mpr
      rw [←L.src]
      exact (L.power_test hn (hh.symm ▸ dvd_mul_right n h) L.a).mpr (dvd_trans u (Nat.gcd_dvd_right _ _))
    · apply (toric_split_iff two el L.sq hi (prim.pow hn sn) true).mpr
      rw [←L.tgt]
      exact (L.power_test hi id L.b).mpr (dvd_trans v (Nat.gcd_dvd_right _ _))

#print axioms test_prime_roots_iff
#print axioms tests_in_split_group
end
end Arxiv.«2211.10788».HosoyaSplitDensity
