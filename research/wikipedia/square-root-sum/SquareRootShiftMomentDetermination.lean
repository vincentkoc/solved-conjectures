import SquareRootShiftMoments

/-! A finite set of integral moments distinguishes different multisets of offsets. -/

set_option pp.fullNames true

namespace PolyTime.RadicalShift

private def vanish (u : List ℕ) (t : ℕ) : ℤ := (u.map fun k : ℕ => (t:ℤ)-(k:ℤ)).prod

private def weighted (a u : List ℕ) (j : ℕ) : ℤ :=
  (a.map fun t => vanish u t * (t:ℤ)^j).sum

private theorem weighted_step (a u : List ℕ) (x j : ℕ) :
    weighted a (x::u) j = weighted a u (j+1) - (x:ℤ)*weighted a u j := by
  induction a with
  | nil => simp [weighted]
  | cons t a ih =>
    change ((t:ℤ)-x)*vanish u t*(t:ℤ)^j+weighted a (x::u) j =
      vanish u t*(t:ℤ)^(j+1)+weighted a u (j+1) - (x:ℤ)*(vanish u t*(t:ℤ)^j+weighted a u j)
    rw [ih,pow_succ]
    ring

private theorem weighted_nil (a : List ℕ) (j : ℕ) : weighted a [] j = (moment a j : ℤ) := by
  induction a with
  | nil => simp [weighted,moment]
  | cons t a ih =>
    change vanish [] t*(t:ℤ)^j+weighted a [] j = ↑(t^j+moment a j)
    simp [vanish,ih]

private theorem weighted_equal (u : List ℕ) {a b : List ℕ} {N : ℕ}
    (h : ∀ j ≤ N, moment a j = moment b j) (j : ℕ) (hj : u.length+j ≤ N) :
    weighted a u j = weighted b u j := by
  induction u generalizing j with
  | nil => simpa only [weighted_nil, Int.natCast_inj] using h j (by simpa using hj)
  | cons k l ih =>
    simp only [List.length_cons] at hj
    rw [weighted_step, weighted_step, ih (j+1) (by omega), ih j (by omega)]

private theorem vanish_zero {u : List ℕ} {x : ℕ} (hx : x ∈ u) : vanish u x = 0 := by
  unfold vanish
  have hm : (0:ℤ) ∈ u.map (fun k : ℕ => (x:ℤ)-k) := List.mem_map.mpr ⟨x,hx,sub_self _⟩
  exact List.prod_eq_zero hm

private theorem vanish_nonzero {u : List ℕ} {x : ℕ} (hx : x ∉ u) : vanish u x ≠ 0 := by
  induction u with
  | nil => simp [vanish]
  | cons t u ih =>
    change ((x:ℤ)-t)*vanish u x ≠ 0
    simp only [List.mem_cons,not_or] at hx
    exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hx.1)) (ih hx.2)

private theorem weighted_count (a u : List ℕ) (x : ℕ) (h : ∀ t ∈ a, t≠x → t ∈ u) :
    weighted a u 0 = (a.count x:ℤ)*vanish u x := by
  induction a with
  | nil => simp [weighted]
  | cons t a ih =>
    have e := ih (fun v hv hn => h v (List.mem_cons_of_mem _ hv) hn)
    change vanish u t*(t:ℤ)^0 + weighted a u 0 = _
    rw [e,pow_zero,mul_one,List.count_cons]
    by_cases ht : t=x
    · subst t; simp; ring
    · simp [ht,vanish_zero (h t (List.mem_cons_self ..) ht)]

def distinctOffsets (a b : List ℕ) : ℕ := (a++b).toFinset.card

theorem distinct_le_length (a b : List ℕ) : distinctOffsets a b ≤ a.length+b.length := by
  simpa [distinctOffsets] using (List.toFinset_card_le (a++b))

theorem perm_of_moments {a b : List ℕ}
    (h : ∀ j < distinctOffsets a b, moment a j = moment b j) : a.Perm b := by
  classical
  apply List.perm_iff_count.mpr
  intro x
  let S := (a++b).toFinset
  by_cases member : x ∈ S
  · let u := (S.erase x).toList
    have hlen : u.length < distinctOffsets a b := by
      simpa [u,distinctOffsets,S] using Finset.card_erase_lt_of_mem member
    have eq := weighted_equal u (fun j (hj : j≤u.length) => h j (hj.trans_lt hlen)) 0 (by simp)
    have ha : ∀ t ∈ a, t≠x → t ∈ u := by
      intro t ht ne
      simp [u,S,ht,ne]
    have hb : ∀ t ∈ b, t≠x → t ∈ u := by
      intro t ht ne
      simp [u,S,ht,ne]
    rw [weighted_count _ _ _ ha,weighted_count _ _ _ hb] at eq
    exact_mod_cast mul_right_cancel₀ (vanish_nonzero (by simp [u] : x ∉ u)) eq
  · have hab : x ∉ a ∧ x ∉ b := by simpa [S] using member
    simp [List.count_eq_zero_of_not_mem hab.1,List.count_eq_zero_of_not_mem hab.2]

theorem first_moment_of_not_perm {a b : List ℕ} (hn : ¬a.Perm b) :
    ∃ r < distinctOffsets a b, (∀ j < r, moment a j = moment b j) ∧ moment a r ≠ moment b r := by
  classical
  have hex : ∃ r, r < distinctOffsets a b ∧ moment a r ≠ moment b r := by
    by_contra! h
    exact hn (perm_of_moments h)
  refine ⟨Nat.find hex,(Nat.find_spec hex).1,?_,(Nat.find_spec hex).2⟩
  intro j hj
  by_contra ne
  exact (Nat.find_min hex hj) ⟨hj.trans (Nat.find_spec hex).1,ne⟩

#print axioms PolyTime.RadicalShift.perm_of_moments
#print axioms PolyTime.RadicalShift.first_moment_of_not_perm

end PolyTime.RadicalShift
