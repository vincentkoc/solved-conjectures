import Green35SidonParabolaFibres
import Green35SidonLegendrePatterns
import Green35SidonSignedDigits

/-! Transfer a deterministic signed pair-sum bound to an actual generalized Sidon
set in every sufficiently large prime plane. -/
namespace Green35SidonParabolas
open Finset Green35SidonCharacterPatterns Green35SidonSignedDigits

private theorem plant {k : ℕ} (e : Fin k→ℤ) (sgn : ∀ i,e i=1 ∨ e i= -1) :
    ∃ N : ℕ, ∀ p [Fact p.Prime], N≤p → ∃ t : ZMod p,
      (∀ i : Fin k,quadraticChar (ZMod p) (t+(i.val:ZMod p))=e i) ∧
      (∀ i j : Fin k,(t+(i.val:ZMod p))+(t+(j.val:ZMod p))≠0) ∧ k≤p ∧ 2<p := by
  classical
  obtain ⟨P,possible⟩ := prescribed_signs_avoiding k (k*k)
  refine ⟨max P (max k 3),?_⟩
  intro p inst big
  have fit : k≤p := by omega
  have odd : ringChar (ZMod p)≠2 := by rw [ringChar.eq (ZMod p) p];omega
  have two : (2:ZMod p)≠0 := Ring.two_ne_zero odd
  let pos (i : Fin k) : ZMod p := -(i.val:ZMod p)
  have inj : Function.Injective pos := by
    intro i j eq
    have same : (i.val:ZMod p)=(j.val:ZMod p) := neg_inj.mp eq
    have lift := congrArg ZMod.val same
    apply Fin.ext
    simpa only [ZMod.val_natCast_of_lt (i.isLt.trans_le fit),ZMod.val_natCast_of_lt (j.isLt.trans_le fit)] using lift
  let S := univ.image pos
  let forbid (ij : Fin k×Fin k) : ZMod p := -((ij.1.val:ZMod p)+ij.2.val)/2
  let F := univ.image forbid
  have cs : S.card=k := by simp [S,card_image_of_injective _ inj]
  have cf : F.card≤k*k := card_image_le.trans (by simp)
  let extended := Function.extend pos e (fun _ : ZMod p => (1:ℤ))
  have agrees (i : Fin k) : extended (pos i)=e i := inj.extend_apply ..
  have signs (a) (ha : a∈S) : extended a=1 ∨ extended a= -1 := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    rw [agrees];exact sgn i
  obtain ⟨t,out,sign⟩ := possible p (by omega) S F cs cf extended signs
  refine ⟨t,?_,?_,fit,by omega⟩
  · intro i
    simpa only [pos,sub_neg_eq_add,agrees] using sign (pos i) (mem_image_of_mem _ (mem_univ _))
  · intro i j h
    apply out
    refine mem_image.mpr ⟨(i,j),mem_univ _,?_⟩
    dsimp [forbid]
    apply (div_eq_iff two).mpr
    linear_combination -h

private theorem char_abs_le_one {p : ℕ} [Fact p.Prime] (x : ZMod p) : |quadraticChar (ZMod p) x|≤1 := by
  by_cases z : x=0
  · simp [z]
  · rcases quadraticChar_dichotomy z with h|h <;> simp [h]

/-- A sign sequence of length `k` controlling signed pair-sum tests by `C`
produces sets of size `k(p-1)+1` with ordered cap `k²+C`. -/
theorem prime_plane_of_test {k C : ℕ} (hk : 0<k) (e : Fin k→ℤ)
    (sgn : ∀ i,e i=1 ∨ e i= -1) (control : TestBound e (C:ℤ)) :
    ∃ N : ℕ, ∀ p [Fact p.Prime], N≤p → ∃ A : Finset (ZMod p×ZMod p),
      A.card=1+k*(p-1) ∧ ∀ z,(ordered A z).card≤k*k+C := by
  classical
  obtain ⟨N,choose⟩ := plant e sgn
  refine ⟨N,?_⟩
  intro p inst large
  obtain ⟨t,sign,avoid,fit,big⟩ := choose p large
  let l (i : Fin k) : ZMod p := t+(i.val:ZMod p)
  have inj : Function.Injective l := by
    intro i j eq
    have same : (i.val:ZMod p)=(j.val:ZMod p) := add_left_cancel eq
    apply Fin.ext
    simpa only [ZMod.val_natCast_of_lt (i.isLt.trans_le fit),ZMod.val_natCast_of_lt (j.isLt.trans_le fit)]
      using congrArg ZMod.val same
  have ln (i) : l i≠0 := by
    intro e
    apply avoid i i
    change l i+l i=0
    rw [e,zero_add]
  let U := univ.image l
  have units (u) (hu : u∈U) : u≠0 := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    exact ln i
  have size : U.card=k := by simp [U,card_image_of_injective _ inj]
  have nonempty : U.Nonempty := card_pos.mp (size ▸ hk)
  refine ⟨basis U,by rw [basis_card U units,size,ZMod.card],?_⟩
  rintro ⟨a,b⟩
  let φ (n : ℕ) := quadraticChar (ZMod p) ((t+t+(n:ZMod p))*b-a^2)
  have test := control φ 1 (fun n => char_abs_le_one _)
  have pos := le_abs_self (∑ i : Fin k,∑ j : Fin k,e i*e j*φ (i.val+j.val))
  have upper := ordered_le_labelled U nonempty a b
  have align (g : ZMod p→ℕ) : (∑ u ∈ U,g u)=∑ i : Fin k,g (l i) := sum_image inj.injOn
  rw [align] at upper
  simp_rw [align] at upper
  have upper' : ((ordered (basis U) (a,b)).card:ℤ)≤
      ∑ i : Fin k,∑ j : Fin k,((pairInputs (l i) (l j) a b).card:ℤ) := by exact_mod_cast upper
  have odd : ringChar (ZMod p)≠2 := by rw [ringChar.eq (ZMod p) p];omega
  have split (i j : Fin k) : ((pairInputs (l i) (l j) a b).card:ℤ)=
      1+e i*e j*φ (i.val+j.val) := by
    rw [pair_count odd (ln i) (ln j) (avoid i j),map_mul,sign i,sign j]
    congr 2
    dsimp [φ,l]
    push_cast
    ring
  simp only [split,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at upper'
  exact_mod_cast (show ((ordered (basis U) (a,b)).card:ℤ)≤(k:ℤ)*k+C by linarith only [upper',pos,test])

/-- Second-order saving in the Cilleruelo–Ruzsa–Vinuesa prime-plane construction
along `k=16^d`. The error is at most `62^d`, where `k^(3/2)=64^d`. -/
theorem signed_digit_planes (d : ℕ) : ∃ N : ℕ, ∀ p [Fact p.Prime], N≤p →
    ∃ A : Finset (ZMod p×ZMod p), A.card=1+16^d*(p-1) ∧
      ∀ z,(ordered A z).card≤(16^d)^2+62^d := by
  obtain ⟨e,sign,bound⟩ := digit_signs d
  simpa only [pow_two,Nat.cast_pow,Nat.cast_ofNat] using
    (prime_plane_of_test (C:=62^d) (by positivity) e sign (by simpa using bound))

#print axioms prime_plane_of_test
#print axioms signed_digit_planes
end Green35SidonParabolas
