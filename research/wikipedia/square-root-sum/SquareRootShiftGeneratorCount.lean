import SquareRootShiftComparison
import SquareRootShiftPrimeLabels

/-! Distinct valuation-one primes force every radicand into any generating input sublist. -/

set_option pp.fullNames true

namespace PolyTime.RadicalShift

open RadicalSeparation

private theorem factor_mem {p : ℕ} (hp : p.Prime) {l : List ℕ} (hd : p ∣ l.prod) :
    ∃ x ∈ l, p ∣ x := by
  induction l with
  | nil => exact (hp.not_dvd_one hd).elim
  | cons a l ih =>
    rcases hp.dvd_mul.mp hd with h | h
    · exact ⟨a,List.mem_cons_self ..,h⟩
    · obtain ⟨x,hx,hp⟩ := ih h
      exact ⟨x,List.mem_cons_of_mem _ hx,hp⟩

private theorem required_generator {v p : ℕ} {ds : List ℕ} (hp : p.Prime) (div : p ∣ v)
    (single : ¬p^2 ∣ v) (unique : ∀ t ∈ ds, p ∣ t → t=v) (span : InSquareSpan ds v) : v ∈ ds := by
  obtain ⟨f,sub,z,eq⟩ := span
  have dz : p∣z := hp.dvd_of_dvd_pow (eq ▸ dvd_mul_of_dvd_left div _)
  have sq : p^2 ∣ v*f.prod := eq ▸ pow_dvd_pow_of_dvd dz 2
  have fd : p∣f.prod := by
    by_contra hn
    exact single (((hp.coprime_iff_not_dvd.mpr hn).pow_left 2).dvd_of_dvd_mul_right sq)
  obtain ⟨t,ht,hdiv⟩ := factor_mem hp fd
  have mem := sub.subset ht
  exact unique t mem hdiv ▸ mem

theorem full_generator_count {N T : ℕ} {p : Fin N → ℕ} {A B ds : List ℕ}
    (labels : ∀ i, (p i).Prime ∧ p i∣T+i.val ∧ ¬(p i)^2∣T+i.val ∧
        ∀ j : Fin N, p i ∣ T+j.val → j=i)
    (perm : (A++B).Perm (translate T (List.range N))) (sub : ds.Sublist (A++B))
    (span : ∀ v ∈ A++B, InSquareSpan ds v) : N ≤ ds.length := by
  classical
  have all (i : Fin N) : T+i.val ∈ ds := by
    have mem : T+i.val ∈ A++B := perm.mem_iff.mpr (List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩)
    apply required_generator (labels i).1 (labels i).2.1 (labels i).2.2.1 _ (span _ mem)
    intro t ht dv
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (perm.mem_iff.mp (sub.subset ht))
    have e := (labels i).2.2.2 ⟨j,List.mem_range.mp hj⟩ dv
    exact congrArg (fun k : Fin N => T+k.val) e
  let f (i : Fin N) : ds.toFinset := ⟨T+i.val,by simpa using all i⟩
  have inj : Function.Injective f := by
    intro i j e
    have h : T+i.val = T+j.val := congrArg Subtype.val e
    exact Fin.ext (Nat.add_left_cancel h)
  have h := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_fin,Fintype.card_coe] at h
  exact h.trans (List.toFinset_card_le _)

#print axioms PolyTime.RadicalShift.full_generator_count

end PolyTime.RadicalShift
