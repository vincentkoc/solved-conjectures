import ButsonSupportRows

/-! Imaginary-entry counts below twice the order force an isolated imaginary entry. -/

set_option pp.fullNames true

open Finset Matrix
namespace ButsonHadamardMatrix.ImaginarySupport

noncomputable def imaginaryCount {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : ℕ :=
  ∑ i, (entries M i).card

noncomputable def heavy {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : Finset (Fin n) :=
  univ.filter fun i => (entries M i).card≠1

theorem count_adjoint {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    imaginaryCount M.conjTranspose=imaginaryCount M := by
  classical
  have f (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
      (entries A i).card = ∑ j, (if j∈entries A i then 1 else 0 : ℕ) := by simp
  unfold imaginaryCount
  simp_rw [f,adjoint_entries]
  rw [sum_comm]

private theorem singleton_exists {n b : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hm : IsButsonHadamard 4 M) (hn : n=4*b+2) (big : 2<n)
    (low : imaginaryCount M<2*(n-1)) : ∃ i, (entries M i).card=1 := by
  by_contra! none
  obtain ⟨r,hr⟩ : ∃ r : Fin n, ∀ i, i≠r → entries M i≠∅ := by
    by_cases empty : ∃ r, entries M r=∅
    · obtain ⟨r,h⟩ := empty
      exact ⟨r,fun i ne e => ne (entries_injective hm hn big (e.trans h.symm))⟩
    · push Not at empty
      exact ⟨⟨0,by omega⟩,fun i _ => (empty i).ne_empty⟩
  have lower : ∀ i ∈ univ.erase r, 2 ≤ (entries M i).card := by
    intro i hi
    have nz := Finset.card_eq_zero.not.mpr (hr i (ne_of_mem_erase hi))
    have h := none i
    omega
  have cmp := sum_le_sum lower
  have eqn := sum_erase_add univ (fun i => (entries M i).card) (mem_univ r)
  change _ = imaginaryCount M at eqn
  simp only [sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,smul_eq_mul] at cmp
  omega

/-- At low total imaginary weight every row has one or at least three imaginary entries. -/
theorem degree_alternative {n b : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hm : IsButsonHadamard 4 M) (hn : n=4*b+2) (big : 2<n)
    (low : imaginaryCount M<2*(n-1)) (i : Fin n) :
    (entries M i).card=1 ∨ 3≤(entries M i).card := by
  obtain ⟨k,one⟩ := singleton_exists hm hn big low
  have par := same_parity hm hn i k
  rw [one,Nat.cast_one] at par
  have nz : (entries M i).card≠0 := by intro e; rw [e] at par; contradiction
  have nt : (entries M i).card≠2 := by intro e; rw [e] at par; exact (by decide : (2:ZMod 2)≠1) par
  omega

theorem heavy_bound {n b : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hm : IsButsonHadamard 4 M) (hn : n=4*b+2) (big : 2<n)
    (low : imaginaryCount M<2*(n-1)) :
    n+2*(heavy M).card ≤ imaginaryCount M := by
  have h (i : Fin n) : 1+2*(if i∈heavy M then 1 else 0) ≤ (entries M i).card := by
    obtain e|e := degree_alternative hm hn big low i
    · simp [heavy,e]
    · simp [heavy,show (entries M i).card≠1 by omega]
      omega
  have z := sum_le_sum (s:=univ) (fun i _ => h i)
  simpa only [sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul,mul_one,sum_boole,Nat.cast_id,filter_mem_eq_inter,univ_inter,imaginaryCount] using z

/-- Below 2(n−1) imaginary entries, a singleton row and singleton column meet. -/
theorem isolated_entry {n b : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hm : IsButsonHadamard 4 M) (hn : n=4*b+2) (big : 2<n)
    (low : imaginaryCount M<2*(n-1)) :
    ∃ r c, entries M r={c} ∧ entries M.conjTranspose c={r} := by
  classical
  let S := univ.filter fun i => (entries M i).card=1
  have has (i : S) : ∃ j, entries M i={j} := card_eq_one.mp (mem_filter.mp i.property).2
  choose f hf using has
  by_contra! miss
  have adj := adjoint_butson hm (by omega)
  have low' := (count_adjoint M) ▸ low
  have targets (i : S) : f i ∈ heavy M.conjTranspose := by
    apply mem_filter.mpr ⟨mem_univ _,?_⟩
    intro h
    obtain ⟨k,hk⟩ := card_eq_one.mp h
    have mem : (i:Fin n) ∈ entries M.conjTranspose (f i) := by rw [adjoint_entries,hf]; simp
    rw [hk,mem_singleton] at mem
    exact miss i (f i) (hf i) (by rwa [mem])
  have inj : Function.Injective (fun i : S => (⟨f i,targets i⟩ : heavy M.conjTranspose)) := by
    intro i j eqn
    have e : f i=f j := congrArg Subtype.val eqn
    exact Subtype.ext (entries_injective hm hn big ((hf i).trans (by rw [e,←hf])))
  have cmp := card_le_card_of_injective inj
  have halves : S.card+(heavy M).card=n := by
    simpa only [S,heavy,card_univ,Fintype.card_fin] using card_filter_add_card_filter_not (s:=univ) (fun i => (entries M i).card=1)
  have a := heavy_bound hm hn big low
  have bnd := heavy_bound adj hn big low'
  rw [count_adjoint] at bnd
  omega

end ButsonHadamardMatrix.ImaginarySupport

#print axioms ButsonHadamardMatrix.ImaginarySupport.heavy_bound
#print axioms ButsonHadamardMatrix.ImaginarySupport.isolated_entry
