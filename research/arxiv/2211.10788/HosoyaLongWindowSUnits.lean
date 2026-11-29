import HosoyaLongWindowIndependence

/-! Removing a prescribed set of prime valuations costs at most one further
site per prime. All other selected sites are independent modulo rational S-units. -/
namespace Arxiv.«2211.10788».WindowRank
open Finset WindowValuations HosoyaPowerIsolation
noncomputable section
open scoped Classical

def outsideCore (T : Finset Site) (S : Finset ℕ) := T.filter fun u =>
  ∃ p : ℕ,p.Prime ∧ p∉S ∧ (∑ v∈T.erase u,(WindowValuations.val v).factorization p)<
    (WindowValuations.val u).factorization p

theorem outside_subset (T : Finset Site) (S : Finset ℕ) : outsideCore T S⊆core T := by
  intro u hu
  obtain ⟨hit,p,pp,_,more⟩ := mem_filter.mp hu
  exact mem_sdiff.mpr ⟨hit,fun bad => (mem_filter.mp bad).2 ⟨p,pp,more⟩⟩

theorem loss_at_primes (T : Finset Site) (S : Finset ℕ) :
    ((core T) \ outsideCore T S).card≤S.card := by
  let E := core T \ outsideCore T S
  let v (p : ℕ) (u : Site) := (WindowValuations.val u).factorization p
  have inT {u : Site} (hu : u∈E) : u∈T := (mem_sdiff.mp (mem_sdiff.mp hu).1).1
  have pick (u : Site) (hu : u∈E) : ∃ p∈S,(∑ j∈T.erase u,v p j)<v p u := by
    obtain ⟨good,excluded⟩ := mem_sdiff.mp hu
    have dom : HasDominantPrime T WindowValuations.val u := by
      by_contra bad;exact (mem_sdiff.mp good).2 (mem_filter.mpr ⟨inT hu,bad⟩)
    obtain ⟨p,pp,more⟩ := dom
    exact ⟨p,Classical.byContradiction (fun h => excluded (mem_filter.mpr ⟨inT hu,p,pp,h,more⟩)),more⟩
  choose! p mem strict using pick
  apply card_le_card_of_injOn p (fun u hu => mem u hu)
  intro u hu w hw eq
  by_contra ne
  have a : v (p u) w≤∑ j∈T.erase u,v (p u) j :=
    single_le_sum (fun j _ => Nat.zero_le (v (p u) j)) (mem_erase.mpr ⟨fun e => ne e.symm,inT hw⟩)
  have b : v (p w) u≤∑ j∈T.erase w,v (p w) j :=
    single_le_sum (fun j _ => Nat.zero_le (v (p w) j)) (mem_erase.mpr ⟨ne,inT hu⟩)
  exact (a.trans_lt (strict u hu)).not_ge (by simpa only [eq] using (b.trans_lt (strict w hw)).le)

theorem outside_defect {n H : ℕ} (T : Finset Site) (sub : T⊆sites n H) (S : Finset ℕ) :
    n*(T.card-(outsideCore T S).card)≤32*(H+1)*(H+10)+n*S.card := by
  have loss := loss_at_primes T S
  rw [card_sdiff_of_subset (outside_subset T S)] at loss
  have le := card_le_card (outside_subset T S)
  have hi := card_le_card (show core T⊆T from sdiff_subset)
  have gap : T.card-(outsideCore T S).card≤T.card-(core T).card+S.card := by omega
  exact (Nat.mul_le_mul_left n gap).trans (by rw [Nat.mul_add];exact Nat.add_le_add_right (core_defect T sub) _)

theorem outside_determinant {n H : ℕ} (T : Finset Site) (sub : T⊆sites n H) (S : Finset ℕ) :
    let G := outsideCore T S
    ∃ D : ℤ, D≠0 ∧ D.natAbs≤G.card.factorial*(n+H+3)^G.card ∧
      ∀ (e : Site → ℤ) (k : ℤ) (a z : ℚˣ), IsRationalSUnit S a →
        (∏ u∈G,siteUnit u^e u)=a*z^k → ∀ u∈G,k∣D*e u := by
  let G := outsideCore T S
  have st : G⊆T := filter_subset ..
  apply window_determinant_outside S G (st.trans sub)
  intro u hu
  obtain ⟨_,p,pp,off,strict⟩ := mem_filter.mp hu
  exact ⟨p,pp,off,lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg (erase_subset_erase _ st) (by intros;omega)) strict⟩

theorem independent_mod_units {n H : ℕ} (T : Finset Site) (sub : T⊆sites n H)
    (S : Finset ℕ) (e : Site → ℤ) :
    IsRationalSUnit S (∏ u∈outsideCore T S,siteUnit u^e u) ↔ ∀ u∈outsideCore T S,e u=0 := by
  obtain ⟨D,dn,_,rows⟩ := outside_determinant T sub S
  constructor
  · intro h u hu
    have dv := rows e 0 _ 1 h (by simp) u hu
    exact (mul_eq_zero.mp (zero_dvd_iff.mp dv)).resolve_left dn
  · intro h
    rw [prod_eq_one (fun u hu => by rw [h u hu,zpow_zero])]
    intro p _ _;simp

theorem coprime_powers_mod_units {n H : ℕ} (T : Finset Site) (sub : T⊆sites n H) (S : Finset ℕ) :
    let G := outsideCore T S
    ∃ d : ℕ, 0<d ∧ d≤G.card.factorial*(n+H+3)^G.card ∧
      ∀ (e : Site → ℤ) (k : ℤ), k.natAbs.Coprime d →
        ((∃ a z : ℚˣ, IsRationalSUnit S a ∧ (∏ u∈G,siteUnit u^e u)=a*z^k) ↔ ∀ u∈G,k∣e u) := by
  obtain ⟨D,dn,cap,rows⟩ := outside_determinant T sub S
  refine ⟨D.natAbs,Int.natAbs_pos.mpr dn,cap,fun e k cp => ?_⟩
  constructor
  · rintro ⟨a,z,unit,eq⟩ u hu
    exact Int.dvd_of_dvd_mul_right_of_gcd_one (rows e k a z unit eq u hu) cp
  · intro h
    refine ⟨1,∏ u∈outsideCore T S,siteUnit u^(e u/k),?_,?_⟩
    · intro p _ _;simp
    · rw [one_mul,←prod_zpow]
      exact prod_congr rfl (fun u hu => by rw [←zpow_mul,Int.ediv_mul_cancel (h u hu)])

#print axioms outside_defect
#print axioms independent_mod_units
#print axioms coprime_powers_mod_units
end
end Arxiv.«2211.10788».WindowRank
