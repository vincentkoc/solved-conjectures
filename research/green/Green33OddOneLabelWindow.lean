import Green33OddResidualStructure
import Green33AsymmetricAlternatives

/-! At odd cyclic orders a fixed additive window beyond one label leaves at most
one unpaired label. At even orders any exception has a divisor in a short range. -/
namespace Green33OddResidual
open Finset Filter Green33AsymmetricGap Green33ReflectionRigidity
open scoped Pointwise Topology

/-- A cyclic exception in this window requires a subgroup of order near √k
whose index is even. -/
theorem window_alternative {q : ℕ+} (A : Finset (ZMod q)) (full : A+A=univ)
    (large : (10:ℝ)^216≤A.card)
    (close : (A.card:ℝ)-Real.sqrt (2*(q:ℝ))≤1+margin/2) :
    (∃ c,unpaired A c≤1) ∨ ∃ h:ℕ, 2*h∣q.val ∧
      0.9*Real.sqrt A.card≤h ∧ (h:ℝ)≤1.25*Real.sqrt A.card := by
  by_cases yes : ∃ c,unpaired A c≤1
  · exact Or.inl yes
  have no c : 2≤unpaired A c := by by_contra! lo;exact yes ⟨c,by omega⟩
  let k := (A.card:ℝ)
  let s := Real.sqrt (2*(q:ℝ))
  have kn : 0≤k := Nat.cast_nonneg _
  have sn : 0≤s := Real.sqrt_nonneg _
  have sq : s^2=2*(q:ℝ) := Real.sq_sqrt (by positivity)
  have g : gap A≤(2+margin)*k := by
    rw [gap,ZMod.card];change k^2-2*(q:ℝ)≤_
    by_cases low : k≤s
    · have z := sq_le_sq' (by linarith : -s≤k) low
      nlinarith only [z,sq,mul_nonneg (by norm_num [margin] : 0≤2+margin) kn]
    · change k-s≤1+margin/2 at close
      have cost := mul_le_mul close (show k+s≤2*k by linarith) (add_nonneg kn sn)
        (show 0≤1+margin/2 by norm_num [margin])
      dsimp only [margin] at cost ⊢
      nlinarith only [cost,sq]
  obtain ⟨_,_,H,even,_,_,_,_,_,_,_,_,hl,hu⟩ := subgroup_obstruction A full large g no
  refine Or.inr ⟨Nat.card H,?_,hl,hu⟩
  obtain ⟨m,e⟩ := even
  refine ⟨m,?_⟩
  have eq := H.index_mul_card
  rw [Nat.card_eq_fintype_card (α:=ZMod q),ZMod.card,e] at eq
  nlinarith only [eq]

/-- The paired subset is preserved by c−x. Thus deleting at most one label
gives exact symmetry at every sufficiently large odd modulus in this window. -/
theorem odd_window :
    ∀ᶠ q : ℕ+ in atTop, Odd q.val → ∀ A : Finset (ZMod q), A+A=univ →
      (A.card:ℝ)-Real.sqrt (2*(q:ℝ))≤1+margin/2 →
      ∃ c,unpaired A c≤1 ∧ reflectedPart (reflectedPart A c) c=reflectedPart A c := by
  let K : ℕ := 10^216
  filter_upwards [eventually_ge_atTop (Nat.succPNat (K^2+2))] with q big
  intro odd A full close
  have order := order_bound A full
  rw [ZMod.card] at order
  have size : K≤A.card := by
    by_contra! h
    have z := Nat.pow_lt_pow_left h (by decide : (2:ℕ)≠0)
    change K^2+2+1≤q.val at big
    omega
  have large : (10:ℝ)^216≤A.card := by dsimp only [K] at size;exact_mod_cast size
  rcases window_alternative A full large close with ⟨c,one⟩|⟨h,div,_,_⟩
  · refine ⟨c,one,?_⟩
    ext x
    exact mem_filter.trans (and_iff_left_of_imp (reflect_mem_iff A c x).mpr)
  · have e : 2∣q.val := (dvd_mul_right 2 h).trans div
    obtain ⟨m,em⟩ := odd
    obtain ⟨n,en⟩ := e
    omega

/-- The pinned endpoint either has witnesses with at most one unmatched label,
or has witnesses requiring more, with the stated additive cost or divisor. -/
theorem ordinary_iff :
    (∀ ε : ℝ, 0<ε → ∃ᶠ q : ℕ+ in atTop, ∃ A : Finset (ZMod q),
      A+A=univ ∧ |(A.card:ℝ)/Real.sqrt q-Real.sqrt 2|<ε) ↔
    endpointWith (fun _ A => ∃ c,unpaired A c≤1) ∨
      endpointWith (fun q A => (∀ c,2≤unpaired A c) ∧
        ((10:ℝ)^216≤A.card → (1+margin/2<(A.card:ℝ)-Real.sqrt (2*(q:ℝ)) ∨
          ∃ h:ℕ, 2*h∣q.val ∧ 0.9*Real.sqrt A.card≤h ∧ (h:ℝ)≤1.25*Real.sqrt A.card))) := by
  constructor
  · intro green
    by_cases yes : endpointWith (fun _ A => ∃ c,unpaired A c≤1)
    · exact Or.inl yes
    right
    unfold endpointWith at yes
    push_neg at yes
    obtain ⟨η,hη,miss⟩ := yes
    intro ε hε
    apply ((green (min ε η) (lt_min hε hη)).and_eventually miss).mono
    rintro q ⟨⟨A,full,near⟩,absent⟩
    have no := absent A full (near.trans_le (min_le_right ..))
    refine ⟨A,full,near.trans_le (min_le_left ..),fun c => no c,?_⟩
    intro large
    by_cases close : (A.card:ℝ)-Real.sqrt (2*(q:ℝ))≤1+margin/2
    · exact Or.inr ((window_alternative A full large close).resolve_left (by
        rintro ⟨c,h⟩;have := no c;omega))
    · exact Or.inl (lt_of_not_ge close)
  · rintro (yes|yes) ε ep <;> exact (yes ε ep).mono fun _ ⟨A,full,near,_⟩ => ⟨A,full,near⟩

#print axioms window_alternative
#print axioms odd_window
#print axioms ordinary_iff
end Green33OddResidual
