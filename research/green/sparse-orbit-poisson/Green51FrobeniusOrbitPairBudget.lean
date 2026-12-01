import Green51PowerOrbitPairFractions
import Green51FrobeniusRandomCoverBounds
import Green51SparseUniformPoissonLaw

/-! # The translated-pair bound for every physical Frobenius exponent -/

open scoped Pointwise

open Finset Green51FibreBalance Green51FrobeniusCubicOrbit Green51PowerOrbitOptima
open Green51RandomFrobeniusShears Green51RandomCubicWindow
open scoped Classical Topology

namespace Green51SparseOrbitCounts

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

noncomputable def orbitError (K : Type*) [Field K] [Fintype K] (j : ℕ) : ℝ :=
  ((orbit K j).card:ℝ)/Fintype.card K+Real.sqrt (Fintype.card K)/(orbit K j).card

theorem orbit_nonempty (j : ℕ) : (orbit K j).Nonempty :=
  ⟨_,mem_image.mpr ⟨(1:Kˣ),mem_univ _,rfl⟩⟩

theorem no_zero_cell (j : ℕ) (p : K×K) (inside : p∈Green51RandomCubicWindow.cells K j) : p≠0 := by
  obtain ⟨z,_,hz⟩ := mem_image.mp (mem_product.mp inside).1
  have nz : p.1≠0 := hz ▸ pow_ne_zero _ z.ne_zero
  exact fun eq => nz (congrArg Prod.fst eq)

theorem pair_row_mem {V : Type*} [AddCommGroup V] (D : Finset V) (a : V) (u : V×V) :
    u∈pairRows D a ↔ u∈D ×ˢ D ∧ u.1+u.2+a∈D := by
  classical
  simp only [pairRows,mem_filter]

theorem orbit_cell_budget {j : ℕ} (pj : 0 < j) (a : K×K) :
    ((pairRows (Green51RandomCubicWindow.cells K j) a).card:ℝ) ≤ ((Green51RandomCubicWindow.cells K j).card:ℝ)^2*orbitError K j := by
  classical
  let H := orbit K j
  let q : ℝ := Fintype.card K
  let h : ℝ := H.card
  have pos : 0 < h := by dsimp only [h,H]; exact_mod_cast card_pos.mpr (orbit_nonempty j)
  have cnt : ((pairRows (Green51RandomCubicWindow.cells K j) a).card:ℝ)=q^2*(tripleCount H a.1:ℝ) := by
    have eq : pairRows (Green51RandomCubicWindow.cells K j) a =
        (((H ×ˢ (univ : Finset K)) ×ˢ (H ×ˢ univ)).filter (fun w => w.1+w.2+a∈H ×ˢ univ)) := by
      ext u
      rw [pair_row_mem,mem_filter]
      rfl
    rw [eq]
    dsimp only [q,H]
    exact_mod_cast cell_pairs (orbit K j) a
  have cap := (div_le_iff₀ (sq_pos_of_pos pos)).mp (orbit_pair_fraction pj a.1)
  have size : ((Green51RandomCubicWindow.cells K j).card:ℝ)=h*q := by simp [Green51RandomCubicWindow.cells,h,q,H]
  rw [cnt,size]
  calc
    _  ≤  q^2*((h/q+Real.sqrt q/h)*h^2) := mul_le_mul_of_nonneg_left cap (sq_nonneg _)
    _ = _ := by change _=(h*q)^2*(h/q+Real.sqrt q/h);ring

theorem square_root_fraction {m s e : ℕ} (hm : 2 ≤ m) (dim : Fintype.card K=2^m)
    (room : 2*s+6*Nat.sqrt m ≤ m) :
    Real.sqrt (Fintype.card K)/((orbit K (2^(e+m)-3)).card:ℝ) ≤ 2/(2:ℝ)^s := by
  let j := 2^(e+m)-3
  have add : e+m-2+2=e+m := by omega
  have dj : degree (e+m-2)=j := by simp [degree,j,add]
  have pj : 0 < j := by rw [←dj];exact degree_pos _
  let q : ℝ := Fintype.card K
  let h : ℝ := (orbit K j).card
  let g : ℝ := j.gcd (Fintype.card K-1)
  have pos : 0 < h := by dsimp only [h];exact_mod_cast card_pos.mpr (orbit_nonempty j)
  have qtwo : 2 ≤ q := by
    dsimp [q]
    exact_mod_cast Fintype.one_lt_card
  have qr := Real.sq_sqrt (show 0 ≤ q by linarith)
  have prod : h*g=q-1 := by
    dsimp only [h,g,q]
    calc
      _ = ((Fintype.card K-1:ℕ):ℝ) := by exact_mod_cast orbit_card (K:=K) pj
      _ = _ := by rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero),Nat.cast_one]
  have idx : g*(2:ℝ)^s ≤ Real.sqrt q := by
    dsimp only [g,q]
    rw [dim,←dj,Nat.cast_pow,Nat.cast_ofNat]
    exact square_root_index (e+m-2) (by omega) room
  have hs : 0 < (2:ℝ)^s := by positivity
  change Real.sqrt q/h  ≤  2/(2:ℝ)^s
  apply (div_le_div_iff₀ pos hs).mpr
  have gp : 0 < g := by dsimp [g];exact_mod_cast Nat.gcd_pos_of_pos_left _ pj
  have step := mul_le_mul_of_nonneg_left idx (Real.sqrt_nonneg q)
  apply (le_of_mul_le_mul_right (a:=g) _ gp)
  nlinarith [step,prod,qr]

end Green51SparseOrbitCounts

#print axioms Green51SparseOrbitCounts.orbitError
#print axioms Green51SparseOrbitCounts.orbit_nonempty
#print axioms Green51SparseOrbitCounts.no_zero_cell
#print axioms Green51SparseOrbitCounts.pair_row_mem
#print axioms Green51SparseOrbitCounts.orbit_cell_budget
#print axioms Green51SparseOrbitCounts.square_root_fraction
