module
public import MatrixNormalCurveConvention
public import PhysicalNormalJetAgreement

/-! Actual signed-coordinate metric jets give native lower-halfspace jets and
one common ambient SPD extension on any compact parameter patch. The derivative
reflection and matrix-entry operations are proved, not supplied as certificates.
The output is in explicit reflected coordinate components; geometric pullback
and compatible physical collar gluing remain downstream. New Codex AI
Codex AI, reusing the independently reviewed Root local compact
metric construction and the attributed physical normal-jet calculus. -/
@[expose] public noncomputable section
namespace WeightedCalderon.InterfaceGluing
open Set Filter CalderonN CalderonPatch CalderonPatch.BoundaryLayer Metric Matrix
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

theorem signed_metric_lower_normal_jets_eq
    {O₁ O₂ : Set (X (m+1))} (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂)
    (g₁ g₂ : MetricField (m+1)) (hg₁ : SmoothMetric O₁ g₁) (hg₂ : SmoothMetric O₂ g₂)
    (V : Set (X m)) (hF₁ : MapsTo normalFacePoint V O₁)
    (hF₂ : MapsTo normalFacePoint V O₂)
    (hJ : ∀ (k : ℕ) (i j : Fin (m+1)),
      EqOn (normalJetAt (fun z => g₁ z i j) k) (normalJetAt (fun z => g₂ z i j) k) V) :
    ∀ (k : ℕ) (p : X m),p∈V →
      iteratedFDerivWithin ℝ k
        (fun q : X m × ℝ => g₁ (signedLayerCoordinates (q.1,-q.2)))
        (lowerHalfSpace (X m)) (p,0) (fun _ => (0,1)) =
      iteratedFDerivWithin ℝ k
        (fun q : X m × ℝ => g₂ (signedLayerCoordinates (q.1,-q.2)))
        (lowerHalfSpace (X m)) (p,0) (fun _ => (0,1)) := by
  let D : Set (X m × ℝ) := signedLayerCoordinates ⁻¹' (O₁∩O₂)
  have hD : IsOpen D := (hO₁.inter hO₂).preimage signedLayerCoordinates.continuous
  have hg₁mat : ContDiffOn ℝ ∞ g₁ O₁ :=
    contDiffOn_pi.mpr (fun i => contDiffOn_pi.mpr (fun j => hg₁.1 i j))
  have hg₂mat : ContDiffOn ℝ ∞ g₂ O₂ :=
    contDiffOn_pi.mpr (fun i => contDiffOn_pi.mpr (fun j => hg₂.1 i j))
  have hA₁ : ContDiffOn ℝ ∞ (fun q : X m × ℝ => g₁ (signedLayerCoordinates q)) D :=
    hg₁mat.comp signedLayerCoordinates.contDiff.contDiffOn (fun _ hq => hq.1)
  have hA₂ : ContDiffOn ℝ ∞ (fun q : X m × ℝ => g₂ (signedLayerCoordinates q)) D :=
    hg₂mat.comp signedLayerCoordinates.contDiff.contDiffOn (fun _ hq => hq.2)
  have hVD : V ×ˢ ({0} : Set ℝ) ⊆ D := by
    rintro ⟨p,t⟩ ⟨hp,ht⟩
    have ht0 : t=0 := mem_singleton_iff.mp ht
    subst t
    exact ⟨by simpa only [signedLayerCoordinates_face] using hF₁ hp,
      by simpa only [signedLayerCoordinates_face] using hF₂ hp⟩
  apply reflected_matrix_lower_normal_jets_eq D hD
    (fun q => g₁ (signedLayerCoordinates q)) (fun q => g₂ (signedLayerCoordinates q))
    hA₁ hA₂ V hVD
  intro k p hp i j
  exact hJ k i j hp

theorem exists_common_signed_metric_extensions_from_normal_jets
    {O₁ O₂ : Set (X (m+1))} (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂)
    (g₁ g₂ : MetricField (m+1)) (hg₁ : SmoothMetric O₁ g₁) (hg₂ : SmoothMetric O₂ g₂)
    (K V : Set (X m)) (hK : IsCompact K) (hV : IsOpen V) (hKV : K⊆V)
    (hF₁ : MapsTo normalFacePoint V O₁) (hF₂ : MapsTo normalFacePoint V O₂)
    (hJ : ∀ (k : ℕ) (i j : Fin (m+1)),
      EqOn (normalJetAt (fun z => g₁ z i j) k) (normalJetAt (fun z => g₂ z i j) k) V) :
    ∃ W : Set (X m),IsOpen W ∧ K⊆W ∧ W⊆V ∧
      ∃ r>0,MapsTo (fun q : X m × ℝ => signedLayerCoordinates (q.1,-q.2))
        (W ×ˢ closedBall (0 : ℝ) r) (O₁∩O₂) ∧
      ∃ B₁ B₂ : X m × ℝ → Mat (m+1),
        ContDiff ℝ ∞ B₁ ∧ ContDiff ℝ ∞ B₂ ∧
        (∀ q,(B₁ q).IsSymm) ∧ (∀ q,(B₂ q).IsSymm) ∧
        EqOn B₁ (fun q => g₁ (signedLayerCoordinates (q.1,-q.2))) (W ×ˢ Icc (-r) 0) ∧
        EqOn B₂ (fun q => g₂ (signedLayerCoordinates (q.1,-q.2))) (W ×ˢ Icc (-r) 0) ∧
        EqOn B₁ B₂ (upperJetHalfSpace (X m)) ∧
        ∀ p∈W,∀ t∈closedBall (0 : ℝ) r,
          (B₁ (p,t)).PosDef ∧ (B₂ (p,t)).PosDef := by
  let C (q : X m × ℝ) := signedLayerCoordinates (q.1,-q.2)
  have hC : ContDiff ℝ ∞ C :=
    signedLayerCoordinates.contDiff.comp (contDiff_fst.prodMk contDiff_snd.neg)
  let D : Set (X m × ℝ) := C ⁻¹' (O₁∩O₂)
  have hD : IsOpen D := (hO₁.inter hO₂).preimage hC.continuous
  have hVD : V ×ˢ ({0} : Set ℝ) ⊆ D := by
    rintro ⟨p,t⟩ ⟨hp,ht⟩
    have ht0 : t=0 := mem_singleton_iff.mp ht
    subst t
    exact ⟨by simpa only [C,neg_zero,signedLayerCoordinates_face] using hF₁ hp,
      by simpa only [C,neg_zero,signedLayerCoordinates_face] using hF₂ hp⟩
  have hg₁mat : ContDiffOn ℝ ∞ g₁ O₁ :=
    contDiffOn_pi.mpr (fun i => contDiffOn_pi.mpr (fun j => hg₁.1 i j))
  have hg₂mat : ContDiffOn ℝ ∞ g₂ O₂ :=
    contDiffOn_pi.mpr (fun i => contDiffOn_pi.mpr (fun j => hg₂.1 i j))
  have hA₁ : ContDiffOn ℝ ∞ (fun q => g₁ (C q)) (lowerHalfSpace (X m)∩D) :=
    (hg₁mat.comp hC.contDiffOn (fun _ hq => hq.1)).mono inter_subset_right
  have hA₂ : ContDiffOn ℝ ∞ (fun q => g₂ (C q)) (lowerHalfSpace (X m)∩D) :=
    (hg₂mat.comp hC.contDiffOn (fun _ hq => hq.2)).mono inter_subset_right
  have hSym₁ : ∀ q∈lowerHalfSpace (X m)∩D,(g₁ (C q)).IsSymm :=
    fun _ hq => (hg₁.2 _ hq.2.1).isHermitian.isSymm
  have hSym₂ : ∀ q∈lowerHalfSpace (X m)∩D,(g₂ (C q)).IsSymm :=
    fun _ hq => (hg₂.2 _ hq.2.2).isHermitian.isSymm
  have hPos₁ : ∀ p∈K,(g₁ (C (p,0))).PosDef :=
    fun p hp => hg₁.2 _ (hVD ⟨hKV hp,mem_singleton 0⟩).1
  have hPos₂ : ∀ p∈K,(g₂ (C (p,0))).PosDef :=
    fun p hp => hg₂.2 _ (hVD ⟨hKV hp,mem_singleton 0⟩).2
  have hNormal := signed_metric_lower_normal_jets_eq hO₁ hO₂ g₁ g₂ hg₁ hg₂ V hF₁ hF₂ hJ
  exact exists_common_local_metric_extensions_from_normal_jets K V hK hV hKV
    D hD hVD (fun q => g₁ (C q)) (fun q => g₂ (C q))
    hA₁ hA₂ hSym₁ hSym₂ hPos₁ hPos₂ hNormal

end WeightedCalderon.InterfaceGluing
