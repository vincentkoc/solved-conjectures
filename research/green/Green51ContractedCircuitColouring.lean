import Green51ExceptionalDirections
import Green51AdaptedCircuitFrame
import Green51AdaptedCircuitWords
import Green51MarkedCircuitColour
import Green51AvoidMarkedPair

/-! # Four colours from a pair of circuit coordinates outside every exceptional support -/

open Finset Green53ParityThreshold Green51NearThreshold
open scoped Classical Pointwise symmDiff
namespace Green51CircuitContraction
open Green51GirthFrame
variable {G : Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]

/-- Two circuit coordinates give a linear four-colouring when their pair avoids all exceptional supports. -/
theorem circuit_four_colouring {D C : Finset G} (m : ShortestOddCircuit D C) (e : ℕ)
    (rank : Module.finrank F G ≤ C.card - 1 + e)
    (room : 2^e * (4 * (e + 1)) * (e + 1).choose 2 < (C.card - 1).choose 2) :
    ∃ f : G →ₗ[F] F × F, ∀ x ∈ D, f x ≠ 0 := by
  classical
  obtain ⟨p, hp⟩ := card_pos.mp (show 0 < C.card by have := m.2.1; rw [Nat.odd_iff] at this; omega)
  let B := C.erase p
  let W := Submodule.span F (C : Set G)
  let Y := centers D C (4 * (e + 1) + 1)
  let K := Submodule.span F (Y : Set G)
  let E := D.filter fun x => x ∉ K ⊔ W
  have bsz : B.card = C.card - 1 := card_erase_of_mem hp
  have wdim : Module.finrank F W = B.card := by
    calc
      _ = Module.finrank F (Submodule.span F (B : Set G)) := congrArg (fun V : Submodule F G => Module.finrank F V) (erase_span m hp).symm
      _ = _ := finrank_span_finset_eq_card (independent_erase m hp)
  have kr : Module.finrank F G ≤ Module.finrank F W + e := by omega
  obtain ⟨ksz, transverse, good⟩ := all_centers m e kr
  change Module.finrank F K ≤ e at ksz
  have es : E.card ≤ 2^e * (4 * (e + 1)) := exceptional_directions m e kr
  obtain ⟨J, jy, js, jspan, ji⟩ := Submodule.exists_finset_span_eq_linearIndepOn F (Y : Set G)
  change Submodule.span F (J : Set G) = K at jspan
  have dis : Disjoint (Submodule.span F (J : Set G)) W := jspan ▸ transverse
  have jsmall : J.card ≤ e := by change J.card = Module.finrank F K at js; omega
  obtain ⟨H, Z, bh, jh, zh, zd, ih, zsmall, reps⟩ := adapted_frame m hp ji dis e (by change Module.finrank F G ≤ B.card + e; omega)
  have pres (x : E) := adapted_word m e jsmall zsmall zd (show J ⊆ Y from jy)
    (mem_filter.mp x.property).1 (reps _ (mem_filter.mp x.property).1)
  choose P pj Q qz S sc odd small equations using pres
  have budget : (univ : Finset E).card * (e + 1).choose 2 < B.card.choose 2 := by
    rw [card_univ, Fintype.card_coe, bsz]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ es) room
  obtain ⟨i, hi, j, hj, ij, miss⟩ := avoid_marked_pair B (univ : Finset E) S (e + 1) (fun x _ => small x) budget
  obtain ⟨f, fc, fk, fz⟩ := marked_colour m hp bh jh zh ih hi
  obtain ⟨l, lc, lk, lz⟩ := marked_colour m hp bh jh zh ih hj
  have marked (x : E) (a : G) (g : G →ₗ[F] F) (outside : a ∉ S x)
      (gc : ∀ z ∈ C, z ≠ a → g z = 1) (gj : Submodule.span F (J : Set G) ≤ g.ker) (gz : ∀ z ∈ Z, g z = 1) :
      g x.val = 1 := by
    have h := congrArg g (equations x)
    have p0 : ∀ z ∈ P x, g z = 0 := fun z hz => LinearMap.mem_ker.mp (gj (Submodule.subset_span (pj x hz)))
    have s1 : ∀ z ∈ S x, g z = 1 := fun z hz => gc z (sc x hz) (fun eq => outside (eq ▸ hz))
    have q1 : ∀ z ∈ Q x, g z = 1 := fun z hz => gz z (qz x hz)
    rw [map_add, map_add, map_sum, map_sum, map_sum, sum_eq_zero p0, zero_add,
      sum_eq_card_nsmul s1, sum_eq_card_nsmul q1] at h
    have parity : (((S x).card + (Q x).card : ℕ) : F) = 1 := by
      obtain ⟨t, eq⟩ := odd x
      rw [eq]; push_cast; rw [show (2:F) = 0 by decide, zero_mul, zero_add]
    simpa only [nsmul_eq_mul, mul_one, ←Nat.cast_add, parity] using h.symm
  refine ⟨f.prod l, ?_⟩
  intro x xd zero
  have n₁ : f x ≠ 1 := fun eq => one_ne_zero (eq.symm.trans (congrArg Prod.fst zero))
  have n₂ : l x ≠ 1 := fun eq => one_ne_zero (eq.symm.trans (congrArg Prod.snd zero))
  by_cases inside : x ∈ K ⊔ W
  · obtain ⟨u, uk, c, cc, rfl⟩ := good x xd inside
    have uj : u ∈ Submodule.span F (J : Set G) := jspan ▸ uk
    by_cases eq : c = i
    · exact n₂ (by rw [map_add, LinearMap.mem_ker.mp (lk uj), zero_add, lc c cc (eq ▸ ij)])
    · exact n₁ (by rw [map_add, LinearMap.mem_ker.mp (fk uj), zero_add, fc c cc eq])
  · let a : E := ⟨x, mem_filter.mpr ⟨xd, inside⟩⟩
    exact (miss a (mem_univ _)).elim (fun h => n₁ (marked a i f h fc fk fz)) (fun h => n₂ (marked a j l h lc lk lz))

/-- A lower bound on odd girth and the ambient rank suffice for the four-colouring criterion. -/
theorem linear_four_colouring (D : Finset G) (g e : ℕ)
    (rank : Module.finrank F G ≤ g - 1 + e)
    (room : 2^e * (4 * (e + 1)) * (e + 1).choose 2 < (g - 1).choose 2)
    (girth : ∀ R ⊆ D, Odd R.card → (∑ r ∈ R, r) = 0 → g ≤ R.card) :
    ∃ f : G →ₗ[F] F × F, ∀ x ∈ D, f x ≠ 0 := by
  rcases choose_circuit D with ⟨f, one⟩|⟨C, m⟩
  · exact ⟨f.prod 0, fun x hx h => one_ne_zero ((one x hx).symm.trans (congrArg Prod.fst h))⟩
  · have size := girth C m.1 m.2.1 m.2.2.1
    exact circuit_four_colouring m e (by omega) (room.trans_le (Nat.choose_le_choose _ (by omega)))

end Green51CircuitContraction
#print axioms Green51CircuitContraction.circuit_four_colouring
#print axioms Green51CircuitContraction.linear_four_colouring
