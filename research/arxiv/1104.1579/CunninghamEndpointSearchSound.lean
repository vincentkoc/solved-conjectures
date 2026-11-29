import CunninghamSparseEndpointRigidity

/-! A successful bounded coefficient search forces equality in every degree at least five. -/

namespace CunninghamChain.EndpointSearch
open Polynomial CoefficientSlices

private lemma final_state (l : ℤ) (a b m : List ℤ) (hshort : m.length≤1)
    (hlen : 6≤(a.reverse++m++b).length)
    (hs : (a.reverse++m++b).sum=0)
    (h₁ : dot (a.reverse++m++b) ((a.reverse++m++b).drop 1)=lagOne l)
    (h₂ : dot (a.reverse++m++b) ((a.reverse++m++b).drop 2)=lagTwo l) :
    terminal l (a,b,squaredNorm m)=true := by
  cases m with
  | nil =>
    have hz : -(a.sum+b.sum)=0 := by simp at hs; omega
    simp only [List.append_nil] at hlen h₁ h₂
    simp only [terminal,Bool.or_eq_true]
    left
    simp only [squaredNorm,List.map_nil,List.sum_nil,hz,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
    tauto
  | cons c rest =>
    have hrest : rest=[] := by simpa using hshort
    subst rest
    have hc : -(a.sum+b.sum)=c := by simp at hs; omega
    simp only [List.append_assoc,List.cons_append,List.nil_append] at hlen h₁ h₂
    simp only [terminal,Bool.or_eq_true]
    right
    simp only [squaredNorm,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,hc,
      Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
    tauto

/-- Orienting the outer coefficients to 1 and the prescribed leading
coefficient uniquely determines the polynomial at every degree at least five. -/
theorem normalized_unique (l : ℤ) {N : ℕ} (hN : 5≤N) (depth : ℕ) (checked : check l depth (initial l)=true)
    (g : ℤ[X]) (dg : g.natDegree≤N) (h₀ : g.coeff 0=1) (h₁ : g.coeff N=l)
    (hg : g*reflect N g=sparse l N*reflect N (sparse l N)) : g=sparse l N := by
  by_contra bad
  let v := g.coeff
  let xs := slice (N+1) v
  let st (n : ℕ) : State := (low v n,high N v n,squaredNorm (middle N v n))
  let Live (s : State) := ∃ n > 0, n+n≤N+1 ∧ s=st n
  obtain ⟨hsum,hE,hL₁,hL₂⟩ := witness_data l hN g dg hg
  have hlen : 6≤xs.length := by simp [xs,slice]; omega
  have miss (s : State) (hl : Live s) : matched l s=false := by
    obtain ⟨n,_,_,rfl⟩ := hl
    apply Bool.eq_false_iff.mpr
    intro hit
    apply bad
    exact rigid_match l hN g dg h₀ hg (beq_iff_eq.mp hit)
  have advance (s : State) (hlive : Live s) :
      terminal l s=true ∨ ∃ c ∈ children l s, Live c := by
    obtain ⟨n,hn,hnN,rfl⟩ := hlive
    let m := middle N v n
    let a := low v n
    let b := high N v n
    have hsp : xs=a.reverse++m++b := split_slice N n hnN v
    have hml : m.length=N+1-n-n := by simp [m,middle,slice]
    by_cases hshort : m.length≤1
    · left
      apply final_state l a b m hshort
      all_goals rw [←hsp]
      all_goals assumption
    · have hlong : n+n+2≤N+1 := by omega
      let x := v n
      let y := v (N-n)
      have hmiddle : m=x::(middle N v (n+1)++[y]) := middle_step N n v hlong
      have hmE := congrArg squaredNorm hmiddle
      simp only [squaredNorm_cons,squaredNorm_append,show squaredNorm []=0 from rfl,add_zero] at hmE
      have hn' : n≤N := by omega
      have hcoeff : (g*reflect N g).coeff n=edgeTarget l n := by
        rw [hg,sparse_correlation l hN hn']
        simp [edgeTarget,show n≠0 by omega,show n≠N-2 by omega,show n≠N-1 by omega,show n≠N by omega]
      rw [correlation g N n hn'] at hcoeff
      have hc := prefix_relation N n v hn hn'
      rw [show v 0=1 from h₀,show v N=l from h₁] at hc
      have hall : y+l*x=edgeTarget l a.length-dot a b.reverse.tail := by
        have hal : a.length=n := by simp [a,low,slice]
        rw [hal]
        dsimp only [a,b,x,y,v] at hc ⊢
        linear_combination hc.symm.trans hcoeff
      have mem := child_mem l a b (squaredNorm m) x y (by omega) hall
      have hdiff : squaredNorm m-(x.natAbs^2+y.natAbs^2)=squaredNorm (middle N v (n+1)) := by omega
      have hl : low v (n+1)=x::a := by simp [low,slice_succ,x,a]
      have hh : high N v (n+1)=y::b := by simp [high,slice_succ,y,b]
      right
      refine ⟨_,mem,n+1,by omega,by omega,?_⟩
      simp only [st,hl,hh,hdiff]
  have sound (j : ℕ) (s : State) (hl : Live s) : check l j s=false := by
    induction j generalizing s with
    | zero => exact miss s hl
    | succ j ih =>
      rw [check,miss s hl,Bool.false_or]
      rcases advance s hl with ht|⟨c,hc,live⟩
      · simp [ht]
      · have no : (children l s).all (check l j)=false := by
          apply Bool.eq_false_iff.mpr
          intro all
          have := List.all_eq_true.mp all c hc
          simp [ih c live] at this
        simp [no]
  have live : Live (initial l) := by
    refine ⟨1,by decide,by omega,?_⟩
    have hl : low v 1=[1] := by simp [low,slice,List.range_succ,v,h₀]
    have hh : high N v 1=[l] := by simp [high,slice,List.range_succ,v,h₁]
    have hsp := split_slice N 1 (by omega) v
    rw [hl,hh] at hsp
    change squaredNorm (slice (N+1) v)=_ at hE
    rw [hsp,squaredNorm_append,squaredNorm_append] at hE
    simp [totalEnergy,squaredNorm] at hE
    simp [initial,st,hl,hh,squaredNorm]
    omega
  have no := sound depth _ live
  simp [checked] at no

private lemma oriented (l : ℤ) {N : ℕ} (hN : 5≤N) (depth : ℕ) (checked : check l depth (initial l)=true)
    (g : ℤ[X]) (dg : g.natDegree≤N) (unit : (g.coeff 0).natAbs=1)
    (hg : g*reflect N g=sparse l N*reflect N (sparse l N)) :
    ∃ s : ℤ, s^2=1 ∧ g=C s*sparse l N := by
  have ep : g.coeff 0*g.coeff N=l := by
    have h := congrArg (fun P : ℤ[X] => P.coeff 0) hg
    simpa [mul_coeff_zero,coeff_reflect,(at_ends l (by omega : 3≤N)).1,
      (at_ends l (by omega : 3≤N)).2] using h
  rcases (show g.coeff 0=1 ∨ g.coeff 0= -1 by omega) with plus|minus
  · rw [plus,one_mul] at ep
    exact ⟨1,by decide,by simpa using normalized_unique l hN depth checked g dg plus ep hg⟩
  · rw [minus,neg_one_mul] at ep
    have hn : (-g)*reflect N (-g)=sparse l N*reflect N (sparse l N) := by simpa using hg
    have eq := normalized_unique l hN depth checked (-g) (by simpa using dg) (by simp [minus])
      (by simpa using ep) hn
    exact ⟨-1,by decide,by simpa using congrArg Neg.neg eq⟩

/-- Every integral polynomial with the same reflected product is the
four-term normalized iterate or its reflection up to sign. -/
theorem rigidity_of_check (l : ℤ) (prime : l.natAbs.Prime) {N : ℕ} (hN : 5≤N) (depth : ℕ) (checked : check l depth (initial l)=true)
    (g : ℤ[X]) (dg : g.natDegree≤N) (hg : g*reflect N g=sparse l N*reflect N (sparse l N)) :
    ∃ s : ℤ, s^2=1 ∧ (g=C s*sparse l N ∨ reflect N g=C s*sparse l N) := by
  have ep : g.coeff 0*g.coeff N=l := by
    have h := congrArg (fun P : ℤ[X] => P.coeff 0) hg
    simpa [mul_coeff_zero,coeff_reflect,(at_ends l (by omega : 3≤N)).1,
      (at_ends l (by omega : 3≤N)).2] using h
  have ab : (g.coeff 0).natAbs*(g.coeff N).natAbs=l.natAbs := by
    rw [←Int.natAbs_mul,ep]
  have split : (g.coeff 0).natAbs=1 ∨ (g.coeff N).natAbs=1 := by
    rcases (Nat.dvd_prime prime).mp ⟨_,ab.symm⟩ with one|whole
    · exact Or.inl one
    · right
      rw [whole] at ab
      apply mul_left_cancel₀ prime.ne_zero
      simpa using ab
  rcases split with u|u
  · obtain ⟨s,hs,eq⟩ := oriented l hN depth checked g dg u hg
    exact ⟨s,hs,Or.inl eq⟩
  · obtain ⟨s,hs,eq⟩ := oriented l hN depth checked (reflect N g)
      (natDegree_reflect_le.trans (max_le le_rfl dg)) (by simpa using u)
      (by simpa [mul_comm (reflect N g) g] using hg)
    exact ⟨s,hs,Or.inr eq⟩


#print axioms normalized_unique
#print axioms rigidity_of_check

end CunninghamChain.EndpointSearch
