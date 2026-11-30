import HosoyaModularIndexRamification

/-! The geometric multiplicity is also the exponent of each monic irreducible factor. -/
namespace Arxiv.«2211.10788».IndexFactorCensus
open Polynomial UniqueFactorizationMonoid
open scoped Polynomial Classical
noncomputable section

theorem root_count_normalized_factor {p : ℕ} [Fact p.Prime] {g F : (ZMod p)[X]}
    (hg : Irreducible g) (hm : g.Monic) (nz : F≠0) {z : AlgebraicClosure (ZMod p)} (hz : g.aeval z=0) :
    (F.map (algebraMap _ _)).rootMultiplicity z=(normalizedFactors F).count g := by
  classical
  let i := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  have hr : (g.map i).IsRoot z := by simpa [IsRoot,i,eval_map_algebraMap] using hz
  have one : (g.map i).rootMultiplicity z=1 :=
    Nat.le_antisymm (rootMultiplicity_le_one_of_separable (PerfectField.separable_of_irreducible hg).map _)
      ((rootMultiplicity_pos (map_ne_zero hg.ne_zero)).mpr hr)
  obtain ⟨q,eqn,nq⟩ := (FiniteMultiplicity.of_not_isUnit hg.not_isUnit nz).exists_eq_pow_mul_and_not_dvd
  have none : ¬(q.map i).IsRoot z := by
    simpa only [IsRoot,i,eval_map_algebraMap] using (hg.dvd_iff_aeval_eq_zero hz).not.mpr nq
  have mapped := congrArg (Polynomial.map i) eqn
  simp only [Polynomial.map_mul,Polynomial.map_pow] at mapped
  have nn : (g.map i)^multiplicity g F*q.map i≠0 := mapped ▸ map_ne_zero nz
  change (F.map i).rootMultiplicity z=_
  rw [mapped,rootMultiplicity_mul nn,rootMultiplicity_eq_zero none,add_zero,←count_roots,roots_pow,
    Multiset.count_nsmul,count_roots,one,mul_one,multiplicity_eq_count_normalizedFactors hg nz,hm.normalize_eq_self]

theorem upper_factor_exponent {p : ℕ} [Fact p.Prime] (hp5 : p≠5) (hp11 : p≠11)
    {h e : ℕ} (hc : ¬p∣e) (r : ℕ) {g : (ZMod p)[X]}
    (hg : Irreducible g) (hm : g.Monic)
    (hd : g∣(upperIndexPolynomial r (e*p^h)).map (Int.castRingHom (ZMod p))) :
    (normalizedFactors ((upperIndexPolynomial r (e*p^h)).map (Int.castRingHom (ZMod p)))).count g=p^h := by
  let K := AlgebraicClosure (ZMod p)
  let F := (upperIndexPolynomial r (e*p^h)).map (Int.castRingHom (ZMod p))
  let i := algebraMap (ZMod p) K
  have eqn : F.map i=(upperIndexPolynomial r (e*p^h)).map (Int.castRingHom K) := by
    rw [Polynomial.map_map]; rfl
  have h5 := (CharP.cast_eq_zero_iff K p 5).not.mpr (fun dv => hp5 ((Nat.dvd_prime (by decide)).mp dv |>.resolve_left (Fact.out : p.Prime).ne_one))
  have h11 := (CharP.cast_eq_zero_iff K p 11).not.mpr (fun dv => hp11 ((Nat.dvd_prime (by decide)).mp dv |>.resolve_left (Fact.out : p.Prime).ne_one))
  obtain ⟨a,b,ha,hb,_,ab,au,bu⟩ := upperIndexForm_conjugate_data K h5 h11 r
  have ep : 0<e := Nat.pos_of_ne_zero fun he => hc (he ▸ dvd_zero _)
  have pp := (Fact.out : p.Prime).pos
  have nz : F≠0 := by
    intro hf
    have ev : F.aeval (-b)=0 := by rw [hf,map_zero]
    rw [upperIndexPolynomial_aeval] at ev
    have nd := ((upperIndexForm_affine_fiber ha hb ab au (by positivity)).mp ev).1
    exact nd (neg_add_cancel _)
  have hs := card_rootSet_eq_natDegree (K:=K) (PerfectField.separable_of_irreducible hg) (IsAlgClosed.splits _)
  have ne : Nonempty (g.rootSet K) := Fintype.card_pos_iff.mp (hs ▸ hg.natDegree_pos)
  obtain ⟨z,hz⟩ := ne.some
  have gz := (mem_rootSet.mp hz).2
  have fz : (F.map i).IsRoot z := by
    simpa [i,IsRoot,eval_map_algebraMap] using (hg.dvd_iff_aeval_eq_zero gz).mpr hd
  change (normalizedFactors F).count g=_
  rw [←root_count_normalized_factor hg hm nz gz,eqn]
  exact upper_geometric_multiplicity hp5 hp11 hc r (eqn ▸ fz)

#print axioms root_count_normalized_factor
#print axioms upper_factor_exponent
end
end Arxiv.«2211.10788».IndexFactorCensus
