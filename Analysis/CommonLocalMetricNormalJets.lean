module
public import LocalClosedSmoothCutoff
public import UniformOpenCompactTube
public import CommonCompactMetricNormalJets
import Mathlib.Tactic
/-! Common smooth symmetric metric extensions from actual LOCAL closed chart
patches and pure normal jets. A genuine compact ambient cutoff constructs the
entire-halfspace inputs; a compact tube lemma constructs ONE common width.
No supplied ambient extension, full mixed jets or positivity tube is used.
Reuse: the independently reviewed compact metric/normal-jet assemblies,
Mathlib Apache-2.0, EllipticPDE compact cutoffs and the attributed pinned
OpenAICalderon BSD-3-Clause halfspace extension. Assembly: Codex AI.
This is a compact coordinate patch; a compatible global physical collar remains
a separate obligation. -/
@[expose] public noncomputable section
namespace WeightedCalderon.InterfaceGluing
open Set Filter Matrix CalderonN Metric
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_common_local_metric_extensions_from_normal_jets
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {n : ℕ} (K O : Set P) (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    (D : Set (P × ℝ)) (hD : IsOpen D) (hOD : O ×ˢ ({0} : Set ℝ) ⊆ D)
    (A₁ A₂ : P × ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA₁ : ContDiffOn ℝ ∞ A₁ (lowerHalfSpace P ∩ D))
    (hA₂ : ContDiffOn ℝ ∞ A₂ (lowerHalfSpace P ∩ D))
    (hSym₁ : ∀ q ∈ lowerHalfSpace P ∩ D,(A₁ q).IsSymm)
    (hSym₂ : ∀ q ∈ lowerHalfSpace P ∩ D,(A₂ q).IsSymm)
    (hPos₁ : ∀ p ∈ K,(A₁ (p,0)).PosDef)
    (hPos₂ : ∀ p ∈ K,(A₂ (p,0)).PosDef)
    (hNormal : ∀ (k : ℕ) (p : P),p ∈ O →
      iteratedFDerivWithin ℝ k A₁ (lowerHalfSpace P) (p,0) (fun _ => (0,1)) =
        iteratedFDerivWithin ℝ k A₂ (lowerHalfSpace P) (p,0) (fun _ => (0,1))) :
    ∃ W : Set P,IsOpen W ∧ K ⊆ W ∧ W ⊆ O ∧
      ∃ r > 0,W ×ˢ closedBall (0 : ℝ) r ⊆ D ∧
      ∃ B₁ B₂ : P × ℝ → Matrix (Fin n) (Fin n) ℝ,
      ContDiff ℝ ∞ B₁ ∧ ContDiff ℝ ∞ B₂ ∧
      (∀ q,(B₁ q).IsSymm) ∧ (∀ q,(B₂ q).IsSymm) ∧
      EqOn B₁ A₁ (W ×ˢ Icc (-r) 0) ∧ EqOn B₂ A₂ (W ×ˢ Icc (-r) 0) ∧
      EqOn B₁ B₂ (upperJetHalfSpace P) ∧
      ∀ p ∈ W,∀ t ∈ closedBall (0 : ℝ) r,
        (B₁ (p,t)).PosDef ∧ (B₂ (p,t)).PosDef := by
  classical
  have hKD : K ×ˢ ({0} : Set ℝ) ⊆ D := fun q hq => hOD ⟨hKO hq.1,hq.2⟩
  obtain ⟨χ,V₀,hχ,_hχc,hχD,hV₀,hKV₀,hV₀D,hχone,_hχrange⟩ :=
    WeightedCalderon.Extension.exists_cutoff_one_near_compact
      (K ×ˢ ({0} : Set ℝ)) D (hK.prod isCompact_singleton) hD hKD
  let pad (A : P × ℝ → Matrix (Fin n) (Fin n) ℝ) :=
    fun q => χ q • A q
  have hPad (A : P × ℝ → Matrix (Fin n) (Fin n) ℝ)
      (hA : ContDiffOn ℝ ∞ A (lowerHalfSpace P ∩ D)) :
      ContDiffOn ℝ ∞ (pad A) (lowerHalfSpace P) :=
    contDiffOn_cutoff_smul_of_open_patch (lowerHalfSpace P) D hD χ hχ hχD A hA
  have hPadEq (A : P × ℝ → Matrix (Fin n) (Fin n) ℝ) :
      EqOn (pad A) A V₀ := by
    intro q hq
    change χ q • A q=A q
    rw [hχone hq,one_smul]
  have hPadSym (A : P × ℝ → Matrix (Fin n) (Fin n) ℝ)
      (hSym : ∀ q ∈ lowerHalfSpace P ∩ D,(A q).IsSymm) :
      ∀ q ∈ lowerHalfSpace P,(pad A q).IsSymm := by
    intro q hq
    by_cases hqD : q ∈ D
    · apply Matrix.IsSymm.ext_iff.mpr
      intro i j
      change χ q*A q j i=χ q*A q i j
      rw [(hSym q ⟨hq,hqD⟩).apply i j]
    · have hχq : χ q=0 := by
        by_contra hn
        exact hqD (hχD (subset_tsupport χ hn))
      apply Matrix.IsSymm.ext_iff.mpr
      intro i j
      change χ q*A q j i=χ q*A q i j
      simp only [hχq,zero_mul]
  let O₀ : Set P := O ∩ (fun p : P => (p,(0 : ℝ))) ⁻¹' V₀
  have hO₀ : IsOpen O₀ :=
    hO.inter (hV₀.preimage (continuous_id.prodMk continuous_const))
  have hKO₀ : K ⊆ O₀ := by
    intro p hp
    exact ⟨hKO hp,hKV₀ ⟨hp,mem_singleton 0⟩⟩
  have hPadJets (A : P × ℝ → Matrix (Fin n) (Fin n) ℝ)
      (k : ℕ) (p : P) (hp : p ∈ O₀) :
      iteratedFDerivWithin ℝ k (pad A) (lowerHalfSpace P) (p,0)=
        iteratedFDerivWithin ℝ k A (lowerHalfSpace P) (p,0) := by
    have hGerm : pad A =ᶠ[𝓝 (p,(0 : ℝ))] A := by
      filter_upwards [hV₀.mem_nhds hp.2] with q hq
      exact hPadEq A hq
    exact (hGerm.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq
      (𝕜 := ℝ) (hPadEq A hp.2) k
  have hPadNormal (k : ℕ) (p : P) (hp : p ∈ O₀) :
      iteratedFDerivWithin ℝ k (pad A₁) (lowerHalfSpace P) (p,0) (fun _ => (0,1)) =
        iteratedFDerivWithin ℝ k (pad A₂) (lowerHalfSpace P) (p,0) (fun _ => (0,1)) := by
    rw [hPadJets A₁ k p hp,hPadJets A₂ k p hp]
    exact hNormal k p hp.1
  have hPadPos₁ (p : P) (hp : p ∈ K) : (pad A₁ (p,0)).PosDef := by
    rw [hPadEq A₁ (hKV₀ ⟨hp,mem_singleton 0⟩)]
    exact hPos₁ p hp
  have hPadPos₂ (p : P) (hp : p ∈ K) : (pad A₂ (p,0)).PosDef := by
    rw [hPadEq A₂ (hKV₀ ⟨hp,mem_singleton 0⟩)]
    exact hPos₂ p hp
  obtain ⟨W₁,hW₁,hKW₁,hW₁O₀,B₁,B₂,hB₁,hB₂,hBS₁,hBS₂,hBE₁,hBE₂,hUpper,
    r₁,hr₁,hPositive⟩ :=
    exists_common_metric_extensions_from_normal_jets K O₀ hK hO₀ hKO₀
      (pad A₁) (pad A₂) (hPad A₁ hA₁) (hPad A₂ hA₂)
      (hPadSym A₁ hSym₁) (hPadSym A₂ hSym₂) hPadPos₁ hPadPos₂ hPadNormal
  obtain ⟨W₂,hW₂,hKW₂,r₂,hr₂,hTube⟩ :=
    exists_uniform_closed_tube_in_open K hK V₀ hV₀ hKV₀
  let r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hRad₁ : closedBall (0 : ℝ) r ⊆ closedBall (0 : ℝ) r₁ :=
    closedBall_subset_closedBall (min_le_left _ _)
  have hRad₂ : closedBall (0 : ℝ) r ⊆ closedBall (0 : ℝ) r₂ :=
    closedBall_subset_closedBall (min_le_right _ _)
  have hNeg : Icc (-r) 0 ⊆ closedBall (0 : ℝ) r := by
    intro t ht
    rw [mem_closedBall_zero_iff,Real.norm_eq_abs]
    exact abs_le.mpr ⟨ht.1,ht.2.trans hr.le⟩
  refine ⟨W₁ ∩ W₂,hW₁.inter hW₂,(fun p hp => ⟨hKW₁ hp,hKW₂ hp⟩),
    (fun p hp => (hW₁O₀ hp.1).1),r,hr,
    (fun q hq => hV₀D (hTube ⟨hq.1.2,hRad₂ hq.2⟩)),
    B₁,B₂,hB₁,hB₂,hBS₁,hBS₂,?_,?_,hUpper,?_⟩
  · intro q hq
    exact (hBE₁ ⟨hq.1.1,hq.2.2⟩).trans
      (hPadEq A₁ (hTube ⟨hq.1.2,hRad₂ (hNeg hq.2)⟩))
  · intro q hq
    exact (hBE₂ ⟨hq.1.1,hq.2.2⟩).trans
      (hPadEq A₂ (hTube ⟨hq.1.2,hRad₂ (hNeg hq.2)⟩))
  · intro p hp t ht
    exact hPositive p hp.1 t (hRad₁ ht)

end WeightedCalderon.InterfaceGluing
