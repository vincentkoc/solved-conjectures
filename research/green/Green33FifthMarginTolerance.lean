import Green33FifthPatternCertificates

/-! The positive margins tolerate an error of one part per million
of the group order in each of the finitely many statistics. -/
namespace Green33CrossDilation

noncomputable def density (r:ℕ):ℝ:=(2-(r:ℝ))/3

set_option maxHeartbeats 5000000 in
theorem certificate_impossible (e:Fin 2) (k:Fin 15) (use:eligible e k=true)
    (Q N P1 P2 S1 S2 U V W bad:ℝ) (pos:0<Q) :
    let p:=density (2*k.val%3)
    let w:=row e k
    let δ:=Q/1000000
    |N-p*Q|≤δ → |P1-p^2*Q|≤δ → |P2-p^2*Q|≤δ →
    |S1-2*Q|≤δ → S2≤6*Q+δ → |U-2*p*Q|≤δ → |V-2*p*Q|≤δ → |W-2*p*Q|≤δ → bad≤δ →
    (w.l:ℝ)*Q+(2*w.ends+w.middle)*N+w.far*P2+2*w.near*P1≤
      2*S2-w.a*S1-w.b*(U+W)-w.c*V+2048*bad → False := by
  dsimp only
  intro hn h1 h2 hs ht hu hv hw hb hall
  obtain ⟨n₁,n₂⟩:=abs_le.mp hn
  obtain ⟨a₁,a₂⟩:=abs_le.mp h1
  obtain ⟨b₁,b₂⟩:=abs_le.mp h2
  obtain ⟨c₁,c₂⟩:=abs_le.mp hs
  obtain ⟨u₁,u₂⟩:=abs_le.mp hu
  obtain ⟨v₁,v₂⟩:=abs_le.mp hv
  obtain ⟨w₁,w₂⟩:=abs_le.mp hw
  clear hn h1 h2 hs hu hv hw
  fin_cases e <;> fin_cases k <;>
    norm_num [eligible,row,density] at * <;>
    linarith only [pos,n₁,n₂,a₁,a₂,b₁,b₂,c₁,c₂,ht,u₁,u₂,v₁,v₂,w₁,w₂,hb,hall]

#print axioms certificate_impossible
end Green33CrossDilation
