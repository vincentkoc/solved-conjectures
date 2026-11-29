import Green35SidonSimpleRootCancellation

/-! Simultaneous prescription of Legendre signs at distinct shifts. -/
namespace Green35SidonCharacterPatterns
open Finset Polynomial
open scoped BigOperators Polynomial

/-- One threshold controls all nonempty products of at most `D` distinct shifts. -/
theorem split_product_cancellation (D H : ℕ) : ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N≤p →
    ∀ S : Finset (ZMod p), S.Nonempty → S.card≤D →
    (H:ℤ)*|∑ x : ZMod p, ∏ a ∈ S, quadraticChar (ZMod p) (x-a)| ≤ p := by
  classical
  let m := H*(D+3)+1
  refine ⟨2*width m D+2*m*D+3,?_⟩
  intro p inst large S nonempty small
  obtain ⟨a,ha⟩ := nonempty
  let f : (ZMod p)[X] := ∏ z ∈ S, (X-C z)
  have root : f.rootMultiplicity a=1 := by
    rw [←count_roots,show f=∏ z ∈ S,(X-C z) from rfl,roots_prod_X_sub_C]
    exact Multiset.count_eq_one_of_mem S.nodup ha
  have deg : f.natDegree≤D := by
    have e := natDegree_prod_of_monic (s:=S) (f:=fun z => (X-C z : (ZMod p)[X]))
      (fun z _ => monic_X_sub_C z)
    simpa [f,natDegree_X_sub_C] using e.trans_le (by simpa using small)
  have ev (x : ZMod p) : quadraticChar (ZMod p) (f.eval x)=∏ a ∈ S,quadraticChar (ZMod p) (x-a) := by
    simp [f,eval_prod,map_prod]
  let V := |∑ x : ZMod p, ∏ a ∈ S,quadraticChar (ZMod p) (x-a)|
  have h := simple_root_cancellation (m:=m) (by dsimp [m];omega) (by omega) f deg a root
  simp only [ev] at h
  change (2*m:ℤ)*V≤_ at h
  have loss : 2*width m D+2*m*D≤p := by omega
  have loss' : 2*(width m D:ℤ)+2*m*D≤p := by exact_mod_cast loss
  have mul : ((D:ℤ)+3)*H≤2*m := by dsimp [m];nlinarith
  have scaled := mul_le_mul_of_nonneg_right mul (abs_nonneg _ : 0≤V)
  change (H:ℤ)*V≤p
  apply (mul_le_mul_iff_right₀ (by positivity : 0<(D:ℤ)+3)).mp
  nlinarith only [scaled,h,loss']

#print axioms split_product_cancellation

/-- Sum the indicator weights over all base points before excluding the forbidden shifts. -/
private theorem pattern_mass {p k : ℕ} [Fact p.Prime] (S : Finset (ZMod p)) (size : S.card=k)
    (e : ZMod p → ℤ) (signs : ∀ a∈S, e a=1 ∨ e a= -1)
    (corr : ∀ U : Finset (ZMod p), U.Nonempty → U.card≤k →
      (2*(2:ℤ)^k)*|∑ x : ZMod p, ∏ a ∈ U,quadraticChar (ZMod p) (x-a)|≤p) :
    (p:ℤ) ≤ 2*∑ x : ZMod p, ∏ a ∈ S,(1+e a*quadraticChar (ZMod p) (x-a)) := by
  classical
  let L := (2:ℤ)^k
  let term (U : Finset (ZMod p)) := ∑ x : ZMod p, ∏ a ∈ U,e a*quadraticChar (ZMod p) (x-a)
  let E := S.powerset.erase ∅
  have low (U) (hu : U∈E) : -(p:ℤ)≤(2*L)*term U := by
    have sub := mem_powerset.mp (mem_of_mem_erase hu)
    have cc := corr U (nonempty_iff_ne_empty.mpr (ne_of_mem_erase hu)) ((card_le_card sub).trans_eq size)
    have co : |∏ a ∈ U,e a|=1 := by
      rw [abs_prod]
      apply prod_eq_one
      intro a ha
      rcases signs a (sub ha) with h|h <;> simp [h]
    have ident : term U=(∏ a ∈ U,e a)*(∑ x : ZMod p, ∏ a ∈ U,quadraticChar (ZMod p) (x-a)) := by
      simp [term,prod_mul_distrib,mul_sum]
    have eq : |term U|=|∑ x : ZMod p, ∏ a ∈ U,quadraticChar (ZMod p) (x-a)| := by
      rw [ident,abs_mul,co,one_mul]
    rw [←eq] at cc
    have t := mul_le_mul_of_nonneg_left (neg_abs_le (term U)) (show 0≤2*L by dsimp [L];positivity)
    dsimp [L] at t ⊢
    linarith only [cc,t]
  have lower := sum_le_sum low
  simp only [sum_const,nsmul_eq_mul,←mul_sum] at lower
  have split := sum_erase_add S.powerset term (show ∅ ∈ S.powerset by simp)
  have empty : term ∅=p := by simp [term,ZMod.card]
  rw [empty] at split
  have count : (E.card:ℤ)≤L := by
    dsimp [L]
    exact_mod_cast (card_le_card (show E⊆S.powerset from erase_subset ..)).trans_eq (card_powerset S |>.trans (congrArg (2^·) size))
  have expansion : (∑ x : ZMod p,∏ a ∈ S,(1+e a*quadraticChar (ZMod p) (x-a)))=∑ U ∈ S.powerset,term U := by
    simp only [prod_one_add,term]
    rw [sum_comm]
  rw [expansion,←split]
  change (p:ℤ)≤2*((∑ U ∈ E,term U)+p)
  have err := mul_le_mul_of_nonneg_right count (Int.natCast_nonneg p)
  apply (mul_le_mul_iff_right₀ (show 0<L by dsimp [L];positivity)).mp
  nlinarith only [lower,err]

/-- Every fixed pattern of quadratic residues and nonresidues occurs off any
prescribed set of bounded cardinality for all sufficiently large primes.
The threshold is uniform in the distinct shifts and the signs. -/
theorem prescribed_signs_avoiding (k B : ℕ) : ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N≤p →
    ∀ S F : Finset (ZMod p), S.card=k → F.card≤B →
    ∀ e : ZMod p → ℤ, (∀ a∈S, e a=1 ∨ e a= -1) →
    ∃ x : ZMod p, x∉F ∧ ∀ a∈S, quadraticChar (ZMod p) (x-a)=e a := by
  classical
  obtain ⟨P,estimate⟩ := split_product_cancellation k (2*2^k)
  refine ⟨max P (2*((B+k)*2^k)+1),?_⟩
  intro p inst large S F size fsize e signs
  have curve := estimate p ((le_max_left ..).trans large)
  have total := pattern_mass S size e signs (by simpa using curve)
  let bad := F∪S
  let weight (x : ZMod p) := ∏ a ∈ S, (1+e a*quadraticChar (ZMod p) (x-a))
  have small : bad.card≤B+k := (card_union_le F S).trans (Nat.add_le_add fsize size.le)
  have factors (x a : ZMod p) (ha : a∈S) :
      0≤1+e a*quadraticChar (ZMod p) (x-a) ∧ 1+e a*quadraticChar (ZMod p) (x-a)≤2 := by
    by_cases z : x-a=0
    · simp [z]
    · rcases signs a ha with h|h <;> rcases quadraticChar_dichotomy z with f|f <;> norm_num [h,f]
  have peak (x) : weight x≤(2:ℤ)^k := by
    calc weight x ≤ ∏ _a ∈ S,(2:ℤ) := prod_le_prod (fun a ha => (factors x a ha).1)
            (fun a ha => (factors x a ha).2)
         _ = _ := by simp [size]
  by_contra! failure
  have outside (x : ZMod p) (hx : x∉bad) : weight x=0 := by
    have nf : x∉F := fun h => hx (mem_union_left _ h)
    have ns : x∉S := fun h => hx (mem_union_right _ h)
    obtain ⟨a,ha,mismatch⟩ := failure x nf
    have z : x-a≠0 := sub_ne_zero.mpr (fun h => ns (h ▸ ha))
    apply prod_eq_zero ha
    rcases signs a ha with h|h <;> rcases quadraticChar_dichotomy z with f|f <;> simp_all
  have total_eq : (∑ x : ZMod p,weight x)=∑ x ∈ bad,weight x := by
    symm
    exact sum_subset (subset_univ _) (fun x _ hx => outside x hx)
  have upper := sum_le_sum fun x (_hx : x∈bad) => peak x
  simp only [sum_const,nsmul_eq_mul] at upper
  change (p:ℤ)≤2*∑ x : ZMod p,weight x at total
  rw [total_eq] at total
  have c : (bad.card:ℤ)≤(B:ℤ)+k := by exact_mod_cast small
  have u := mul_le_mul_of_nonneg_right c (show 0≤(2:ℤ)^k by positivity)
  have n : 2*((B+k)*2^k)<p := by omega
  have cut : 2*(((B:ℤ)+k)*2^k)<p := by exact_mod_cast n
  linarith only [total,upper,u,cut]

#print axioms prescribed_signs_avoiding
end Green35SidonCharacterPatterns
