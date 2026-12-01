import SubprimeCyclePathSupport

/-! Weights of paths and the recurrence for the four entries of the transfer matrix. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».CycleHeight

def weight {ι : Type*} (d : ι → ℕ) (s : Finset ι) : ℚ := 1 / (∏ j ∈ s, d j : ℕ)

def mass {ι : Type*} (d : ι → ℕ) (l : List (Finset ι)) : ℚ := (l.map (weight d)).sum

@[simp] theorem mass_append {ι : Type*} (d : ι → ℕ) (a b : List (Finset ι)) :
    mass d (a ++ b) = mass d a + mass d b := by simp [mass]

theorem weight_insert {ι : Type*} [DecidableEq ι] (d : ι → ℕ) {i : ι} {s : Finset ι}
    (h : i ∉ s) : weight d (insert i s) = (1/(d i : ℚ)) * weight d s := by
  simp [weight, Finset.prod_insert h, div_eq_mul_inv, mul_comm]

theorem mass_extend {ι : Type*} [DecidableEq ι] (d : ι → ℕ) {i : ι} (l : List (Finset ι))
    (h : ∀ u ∈ l, i ∉ u) : mass d (l.map (insert i)) = (1/(d i : ℚ))*mass d l := by
  induction l with
  | nil => simp [mass]
  | cons a l ih =>
    have h' := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    simp only [List.map_cons, mass, List.sum_cons] at h' ⊢
    rw [weight_insert d (h a (List.mem_cons_self ..)), h',mul_add]

structure Transfer where
  a : ℚ
  b : ℚ
  c : ℚ
  e : ℚ
  deriving DecidableEq

def matrixOf {ι : Type*} [DecidableEq ι] (d : ι → ℕ) (t : List ι) : Transfer :=
  ⟨mass d (paths t).a, mass d (paths t).b, mass d (paths t).c,
    mass d (paths t).rest + weight d t.toFinset⟩

theorem matrix_cons {ι : Type*} [DecidableEq ι] (d : ι → ℕ) {i : ι} {t : List ι}
    (hi : i ∉ t) : matrixOf d (i :: t) =
    let u := matrixOf d t
    ⟨u.c, u.e, (1/(d i : ℚ))*(u.a+u.c), (1/(d i : ℚ))*(u.b+u.e)⟩ := by
  have h := paths_supported t
  have hn : i ∉ t.toFinset := by simpa using hi
  have no (a b : List (Finset ι)) (ha : Supported a t.toFinset) (hb : Supported b t.toFinset) :
      ∀ s ∈ a ++ b, i ∉ s := fun s hs his => hn ((List.mem_append.mp hs).elim (ha s) (hb s) his)
  simp only [matrixOf, paths, mass_append, List.toFinset_cons,
    mass_extend d _ (no _ _ h.1 h.2.2.1), mass_extend d _ (no _ _ h.2.1 h.2.2.2),
    weight_insert d hn]
  simp [mass, mul_add, add_assoc]

#print axioms Arxiv.«1207.5099».CycleHeight.mass_extend
#print axioms Arxiv.«1207.5099».CycleHeight.matrix_cons

end Arxiv.«1207.5099».CycleHeight
