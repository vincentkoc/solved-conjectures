import Green19BinaryHoleTemplates

/-! The exact nonzero-direction minimum at every reciprocal binary hole density
with at least four quotient elements. -/

open Green19BinaryHoleTemplates Green19CornerQuotientModels Green19RoundedCornerBounds
open Green19AggregateCornerCount Green19AllDirectionCollisions Green19QuotientTransversalCounts

namespace Green19BinaryCornerMinimum

theorem exact {n j : ℕ} (hj : 2≤j) (hn : j≤n) :
    let N : ℤ := 2^n
    let h : ℤ := 2^(n-j)
    ∃ A : Finset (𝔽₂ n × 𝔽₂ n), (A.card:ℤ)=N*(N-h) ∧
      count A=N*(N-h)*(N-2*h-1) ∧
      ∀ A' : Finset (𝔽₂ n × 𝔽₂ n), A'.card=A.card → count A≤count A' := by
  classical
  let K := GaloisField 2 j
  let _ : Fintype K := Fintype.ofFinite _
  let φ := field_map hn hj
  let hf := field_surjective hn hj
  obtain ⟨σ,hi,hs⟩ := field_slope hj
  let A := occupied φ σ
  have cardG : (Fintype.card (𝔽₂ n):ℤ)=2^n := by simp
  have cardQ : (Fintype.card K:ℤ)=2^j := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card 2 j (by omega)]
    norm_cast
  have h := multiplicity_card φ hf
  rw [cardQ,cardG] at h
  have powers : (2:ℤ)^j*2^(n-j)=2^n := by rw [← pow_add,Nat.add_sub_of_le hn]
  have mult : Green19QuotientTransversalCounts.multiplicity φ 0=2^(n-j) :=
    mul_left_cancel₀ (by positivity : (2:ℤ)^j≠0) (h.trans powers.symm)
  obtain ⟨sz,ct,least⟩ := sharp φ hf σ hi hs
  change size (hole A)=_ at sz
  change count A=lower _ (size (hole A)) _ 0 at ct
  rw [cardG,mult] at sz ct
  have num := size_holes A
  rw [cardG,sz] at num
  refine ⟨A,?_,?_,least⟩
  · linarith only [num]
  · rw [ct,sz,lower]
    ring

end Green19BinaryCornerMinimum
