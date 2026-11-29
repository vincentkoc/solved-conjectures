import HosoyaPrimaryTowerBounds
import HosoyaJointRootCounts

/-! On inert primes, the quadratic obstruction detects the entire dyadic Dickson tower. -/
namespace Arxiv.«2211.10788».OddHosoyaAction.Inert
open PrimaryObstructions DicksonDivisors
noncomputable section

private theorem two {K : Type*} [CommRing K] (x : K) : D 2 x=x^2-2 := by
  simp [D]
  ring

private theorem preimage_step {K : Type*} [Field K] [Fintype K]
    (minus : IsSquare (-1:K)) {y : K} (non : ¬IsSquare (y^2-4)) :
    ∃ z : K, (D 2 z=y ∨ D 2 z= -y) ∧ ¬IsSquare (z^2-4) := by
  classical
  have either : IsSquare (2+y) ∨ IsSquare (2-y) := by
    by_contra! bad
    have q := quadraticChar_neg_one_iff_not_isSquare.mpr non
    have a := quadraticChar_neg_one_iff_not_isSquare.mpr bad.1
    have b := quadraticChar_neg_one_iff_not_isSquare.mpr bad.2
    have m := (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr (one_ne_zero : (1:K)≠0))).mpr minus
    rw [show y^2-4=(-1)*(2+y)*(2-y) by ring,map_mul,map_mul,m,a,b] at q
    norm_num at q
  have descend (z : K) (e : D 2 z=y ∨ D 2 z= -y) : ¬IsSquare (z^2-4) := by
    intro sq
    apply non
    have eq : y^2-4=z^2*(z^2-4) := by
      have hsq : (z^2-2)^2=y^2 := by
        rcases e with h|h
        · rw [two] at h; rw [h]
        · rw [two] at h; rw [h]; ring
      linear_combination -hsq
    rw [eq]
    exact (IsSquare.sq z).mul sq
  obtain ⟨z,e⟩|⟨z,e⟩ := either
  · have h : D 2 z=y := by rw [two]; linear_combination -e
    exact ⟨z,Or.inl h,descend z (Or.inl h)⟩
  · have h : D 2 z= -y := by rw [two]; linear_combination -e
    exact ⟨z,Or.inr h,descend z (Or.inr h)⟩

private theorem lifts {K : Type*} [Field K] [Fintype K] (minus : IsSquare (-1:K))
    {y t : K} (first : D 2 y=t) (non : ¬IsSquare (y^2-4)) (j : ℕ) :
    ∃ z : K, D (2^(j+1)) z=t ∧ ¬IsSquare (z^2-4) := by
  induction j with
  | zero => simpa using (show ∃ z : K, D 2 z=t ∧ ¬IsSquare (z^2-4) from ⟨y,first,non⟩)
  | succ j ih =>
    obtain ⟨u,hu,nu⟩ := ih
    obtain ⟨z,hz,nz⟩ := preimage_step minus nu
    refine ⟨z,?_,nz⟩
    rw [pow_succ 2 (j+1),compose]
    rcases hz with e|e
    · rwa [e]
    · rw [e,pow_succ 2 j,compose,two] at *
      simpa only [neg_sq] using hu

private theorem n7 {p : ℕ} (hp : 11<p) : (7:ZMod p)≠0 := by
  exact fun e => (Nat.not_dvd_of_pos_of_lt (by decide : 0<7) (by omega : 7<p))
    ((ZMod.natCast_eq_zero_iff 7 p).mp e)

private theorem n11 {p : ℕ} (hp : 11<p) : (11:ZMod p)≠0 := by
  exact fun e => (Nat.not_dvd_of_pos_of_lt (by decide : 0<11) hp) ((ZMod.natCast_eq_zero_iff 11 p).mp e)

theorem target_two {p : ℕ} [Fact p.Prime] (hp : 11<p) :
    (∃ y : ZMod p, 11*D 2 y=27) ↔ IsSquare (11:ZMod p) := by
  constructor
  · rintro ⟨y,h⟩
    rw [two] at h
    have nz : y≠0 := by
      intro e
      rw [e] at h
      apply pow_ne_zero 2 (n7 hp)
      linear_combination -h
    refine ⟨7/y,?_⟩
    field_simp [nz]
    linear_combination h
  · rintro ⟨w,hw⟩
    have nz : w≠0 := fun e => n11 hp (by simpa [e] using hw)
    refine ⟨7/w,?_⟩
    rw [two]
    field_simp [nz]
    linear_combination 49*hw

private theorem source_two (p : ℕ) [Fact p.Prime] :
    (∃ x : ZMod p, D 2 x= -3) ↔ IsSquare (-1:ZMod p) := by
  constructor
  · rintro ⟨x,h⟩; refine ⟨x,?_⟩; rw [two] at h; linear_combination -h
  · rintro ⟨x,h⟩; refine ⟨x,?_⟩; rw [two]; linear_combination -h

theorem dyadic_failure_iff {p : ℕ} [Fact p.Prime] (hp : 11<p) (inert : ¬IsSquare (5:ZMod p)) :
    (∃ e, 0<e ∧ fails (2^e) p) ↔ JointExclusion.quadraticObstruction p := by
  constructor
  · rintro ⟨e,he,⟨x,hx⟩,absent⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    have src := hx
    rw [pow_succ',compose] at src
    have minus := (source_two p).mp ⟨_,src⟩
    refine ⟨minus,?_⟩
    intro square
    obtain ⟨y,hy⟩ := (target_two hp).mpr square
    let t : ZMod p := 27/11
    have first : D 2 y=t := (eq_div_iff (n11 hp)).mpr (by simpa [mul_comm] using hy)
    have nt : ¬IsSquare (t^2-4) := by
      rintro ⟨a,ha⟩
      apply inert
      refine ⟨11*a/7,?_⟩
      dsimp [t] at ha
      field_simp [n11 hp] at ha
      field_simp [n7 hp]
      linear_combination ha
    have ny : ¬IsSquare (y^2-4) := by
      intro sq
      apply nt
      have eq : t^2-4=y^2*(y^2-4) := by rw [←first,two]; ring
      rw [eq]; exact (IsSquare.sq y).mul sq
    obtain ⟨z,hz,_⟩ := lifts minus first ny j
    refine absent ⟨z,?_⟩
    rw [hz,←first,hy]
  · rintro ⟨minus,no⟩
    exact ⟨1,by decide,by simpa only [pow_one,fails,source_two,target_two hp] using And.intro minus no⟩

#print axioms target_two
#print axioms dyadic_failure_iff
end
end Arxiv.«2211.10788».OddHosoyaAction.Inert
