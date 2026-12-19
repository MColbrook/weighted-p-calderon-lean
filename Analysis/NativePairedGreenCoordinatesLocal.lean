module
public import BareGreenLocalMetricExtension

public import NativePairedGreenCoordinatesAgreement
public import NativePairedGreenCoordinatesGeometry

/-! Native-distribution paired Green coordinates in ARBITRARY original smooth coordinates near a genuine known side. A connected ball and compact separated pole ball are constructed internally. The SAME finite actual poles and coefficients give paired smooth IFT charts, one common target, genuine harmonic pulled metrics, a full independent trace-free Hessian basis, metric/scalar-kernel agreement on the open overlap image, and actual equal complete second jets at its closure contact. The native distribution is not silently composed through a nonlinear chart; that extra covariance statement is not part of this theorem. Codex AI reuses its native range/localization and root's checked paired IFT/metric/jet calculus with attribution. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace Filter Metric
open CalderonN WeightedCalderon.GreenSource
open scoped ENNReal Sobolev ContDiff Distributions Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
variable {m : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin (m+1))

theorem native_local_paired_green_harmonic_coordinates
    (hn : 2 ≤ m+1)
    (S : Opens Y) (g₁ : MetricField (m+1)) (hg₁ : SmoothMetric (S : Set Y) g₁)
    (T₁ : 𝓓'(nativeProductDomain S S,ℝ))
    (hT₁ : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      T₁ (nativeFirstVariableMetricNegativeTestCLM (Nat.succ_pos m) S S g₁ hg₁ Ψ) =
        ∫ x, Ψ (x,x)*chartVolume g₁ x ∂volume.restrict (S : Set Y))
    (hSym₁ : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ), T₁ Ψ = T₁ (nativeProductTestSwap S S Ψ))
    (G₁ : Y × Y → ℝ) (hG₁ : ContDiffOn ℝ ∞ G₁ (OffDiagonal (S : Set Y)))
    (hToff₁ : T₁.comp (TestFunction.monoCLM ℝ :
        𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ)) =
      Distribution.ofFun (nativeOffDiagonalDomain S)
        (fun z : Y × Y => chartVolume g₁ z.1*G₁ z*chartVolume g₁ z.2)
        (volume.restrict (nativeOffDiagonalDomain S : Set (Y × Y))) ⊤)

    (g₂ : MetricField (m+1)) (hg₂ : SmoothMetric (S : Set Y) g₂)
    (T₂ : 𝓓'(nativeProductDomain S S,ℝ))
    (hT₂ : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      T₂ (nativeFirstVariableMetricNegativeTestCLM (Nat.succ_pos m) S S g₂ hg₂ Ψ) =
        ∫ x, Ψ (x,x)*chartVolume g₂ x ∂volume.restrict (S : Set Y))
    (hSym₂ : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ), T₂ Ψ = T₂ (nativeProductTestSwap S S Ψ))
    (G₂ : Y × Y → ℝ) (hG₂ : ContDiffOn ℝ ∞ G₂ (OffDiagonal (S : Set Y)))
    (hToff₂ : T₂.comp (TestFunction.monoCLM ℝ :
        𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ)) =
      Distribution.ofFun (nativeOffDiagonalDomain S)
        (fun z : Y × Y => chartVolume g₂ z.1*G₂ z*chartVolume g₂ z.2)
        (volume.restrict (nativeOffDiagonalDomain S : Set (Y × Y))) ⊤)

    {W : Set Y} (hW : IsOpen W) (hWS : W ⊆ (S : Set Y))
    (hside : ContainsSmoothSide (S : Set Y) W)
    (hMetric : EqOn g₁ g₂ W) (hGreen : EqOn G₁ G₂ (OffDiagonal W)) :
    ∃ (q : Y) (r : ℝ), 0 < r ∧ IsCompact (closedBall q r) ∧
      closedBall q r ⊆ W ∧ (0 : Y) ∉ closedBall q r ∧
    ∃ (k : ℕ) (a : Fin k → ball q r)
      (c : Fin (m+1) → (Fin k → ℝ)) (ℓ : ℕ) (b : Fin ℓ → (Fin k → ℝ))
      (e₁ e₂ : OpenPartialHomeomorph Y Y),
      (Function.Injective a ∧ (0 : Y) ∈ e₁.source ∧ (0 : Y) ∈ e₂.source ∧
      e₁.source ⊆ (S : Set Y) ∧ e₂.source ⊆ (S : Set Y) ∧
      (∀ x ∈ e₁.source,∀ i,x ≠ (a i : Y)) ∧
      (∀ x ∈ e₂.source,∀ i,x ≠ (a i : Y)) ∧
      e₁.target = e₂.target ∧ e₁ (0 : Y) = e₂ (0 : Y) ∧
      (∀ x ∈ e₁.source,∀ i,e₁ x i =
        finiteScalarFamily (fun j y => G₁ (y,(a j : Y))) (c i) x) ∧
      (∀ x ∈ e₂.source,∀ i,e₂ x i =
        finiteScalarFamily (fun j y => G₂ (y,(a j : Y))) (c i) x) ∧
      ContDiffOn ℝ ∞ e₁ e₁.source ∧ ContDiffOn ℝ ∞ e₁.symm e₁.target ∧
      ContDiffOn ℝ ∞ e₂ e₂.source ∧ ContDiffOn ℝ ∞ e₂.symm e₂.target ∧
      CalderonN.SmoothMetric e₁.target (CalderonN.pullbackMetric g₁ e₁.symm) ∧
      CalderonN.SmoothMetric e₂.target (CalderonN.pullbackMetric g₂ e₂.symm) ∧
      CalderonN.HarmonicCoordinates e₁.target (CalderonN.pullbackMetric g₁ e₁.symm) ∧
      CalderonN.HarmonicCoordinates e₂.target (CalderonN.pullbackMetric g₂ e₂.symm) ∧
      (∀ d : Fin k → ℝ,CalderonN.Harmonic e₁.target
        (CalderonN.pullbackMetric g₁ e₁.symm)
        (finiteScalarFamily (fun j y => G₁ (y,(a j : Y))) d ∘ e₁.symm)) ∧
      (∀ d : Fin k → ℝ,CalderonN.Harmonic e₂.target
        (CalderonN.pullbackMetric g₂ e₂.symm)
        (finiteScalarFamily (fun j y => G₂ (y,(a j : Y))) d ∘ e₂.symm)) ∧
      LinearIndependent ℝ (fun i => CalderonN.hessian
        (finiteScalarFamily (fun j y => G₁ (y,(a j : Y))) (b i) ∘ e₁.symm) (e₁ (0 : Y))) ∧
      (∀ H : CalderonN.Mat (m+1),
        H ∈ Submodule.span ℝ (range fun i => CalderonN.hessian
          (finiteScalarFamily (fun j y => G₁ (y,(a j : Y))) (b i) ∘ e₁.symm) (e₁ (0 : Y))) ↔
          H.transpose = H ∧ (((CalderonN.pullbackMetric g₁ e₁.symm) (e₁ (0 : Y)))⁻¹ * H).trace = 0) ∧
      (let O := e₁ '' (W ∩ (e₁.source ∩ e₂.source))
       IsOpen O ∧ O ⊆ e₁.target ∩ e₂.target ∧ e₁ (0 : Y) ∈ closure O ∧
       EqOn e₁.symm e₂.symm O ∧
       ∀ d : Fin k → ℝ,EqOn
         (finiteScalarFamily (fun j y => G₁ (y,(a j : Y))) d ∘ e₁.symm)
         (finiteScalarFamily (fun j y => G₂ (y,(a j : Y))) d ∘ e₂.symm) O)) ∧
      (let O := e₁ '' (W ∩ (e₁.source ∩ e₂.source))
       EqOn (pullbackMetric g₁ e₁.symm) (pullbackMetric g₂ e₂.symm) O ∧
       EqOn (fun p => G₁ (e₁.symm p.1,e₁.symm p.2))
         (fun p => G₂ (e₂.symm p.1,e₂.symm p.2)) (OffDiagonal O)) ∧
      (∀ d : Fin k → ℝ,
        (finiteScalarFamily (fun j y => G₁ (y,(a j : Y))) d ∘ e₁.symm) (e₁ (0 : Y)) =
          (finiteScalarFamily (fun j y => G₂ (y,(a j : Y))) d ∘ e₂.symm) (e₁ (0 : Y)) ∧
        fderiv ℝ (finiteScalarFamily (fun j y => G₁ (y,(a j : Y))) d ∘ e₁.symm) (e₁ (0 : Y)) =
          fderiv ℝ (finiteScalarFamily (fun j y => G₂ (y,(a j : Y))) d ∘ e₂.symm) (e₁ (0 : Y)) ∧
        hessian (finiteScalarFamily (fun j y => G₁ (y,(a j : Y))) d ∘ e₁.symm) (e₁ (0 : Y)) =
          hessian (finiteScalarFamily (fun j y => G₂ (y,(a j : Y))) d ∘ e₂.symm) (e₁ (0 : Y))) := by
  classical
  have h0S : (0 : Y) ∈ (S : Set Y) := by
    obtain ⟨V,s,hV,h0V,hVS,hs,hs0,hDs,hneg⟩ := hside
    exact hVS h0V
  obtain ⟨R,hR,hBS⟩ := Metric.isOpen_iff.mp S.isOpen 0 h0S
  let B : Opens Y := ⟨ball 0 R,isOpen_ball⟩
  let A : Set Y := W ∩ (B : Set Y)
  have h0B : (0 : Y) ∈ (B : Set Y) := mem_ball_self hR
  have hConnB : IsConnected (B : Set Y) :=
    (convex_ball (0 : Y) R).isConnected ⟨0,h0B⟩
  have hBS' : B ≤ S := hBS
  have hA : IsOpen A := hW.inter B.isOpen
  have hsideB : ContainsSmoothSide (B : Set Y) A :=
    containsSmoothSide_inter_neighborhood hside B.isOpen h0B
  have hAne : A.Nonempty := by
    by_contra hn
    have hempty : A = ∅ := not_nonempty_iff_eq_empty.mp hn
    simpa only [hempty,closure_empty,mem_empty_iff_false] using hsideB.mem_closure
  have hgB₁ : SmoothMetric (B : Set Y) g₁ :=
    ⟨fun i j => (hg₁.1 i j).mono hBS,fun x hx => hg₁.2 x (hBS hx)⟩
  have hgB₂ : SmoothMetric (B : Set Y) g₂ :=
    ⟨fun i j => (hg₂.1 i j).mono hBS,fun x hx => hg₂.2 x (hBS hx)⟩
  let T₁B := T₁.comp (TestFunction.monoCLM ℝ : 𝓓(nativeProductDomain B B,ℝ) →L[ℝ]
    𝓓(nativeProductDomain S S,ℝ))
  let T₂B := T₂.comp (TestFunction.monoCLM ℝ : 𝓓(nativeProductDomain B B,ℝ) →L[ℝ]
    𝓓(nativeProductDomain S S,ℝ))
  have hG₁B : ContDiffOn ℝ ∞ G₁ (OffDiagonal (B : Set Y)) :=
    hG₁.mono (fun _ hz => ⟨hBS hz.1,hBS hz.2.1,hz.2.2⟩)
  have hG₂B : ContDiffOn ℝ ∞ G₂ (OffDiagonal (B : Set Y)) :=
    hG₂.mono (fun _ hz => ⟨hBS hz.1,hBS hz.2.1,hz.2.2⟩)
  have hGA : EqOn G₁ G₂ (OffDiagonal A) :=
    fun _ hz => hGreen ⟨hz.1.1,hz.2.1.1,hz.2.2⟩
  obtain ⟨q,r,hr,hCompact,hClosed,h0Closed⟩ :=
    exists_known_side_compact_pole_ball hA hsideB
  let C : Set Y := ball q r
  have hC : IsOpen C := isOpen_ball
  have hCne : C.Nonempty := Metric.nonempty_ball.mpr hr
  have hCA : C ⊆ A := ball_subset_closedBall.trans hClosed
  have h0C : (0 : Y) ∉ C := fun hx => h0Closed (ball_subset_closedBall hx)
  have hMetricA : EqOn g₁ g₂ A := fun x hx => hMetric hx.1
  obtain ⟨k,a,c,ℓ,b,e₁,e₂,hData,hMatch,hJets⟩ :=
    exists_native_paired_green_coordinates_with_contact_jets hn
      B g₁ hgB₁ T₁B
      (native_metric_green_first_law_restrict (Nat.succ_pos m) B S hBS' g₁ hgB₁ hg₁ T₁ hT₁)
      (native_metric_green_symmetry_restrict B S hBS' T₁ hSym₁)
      G₁ hG₁B (native_metric_green_offDiagonal_restrict B S hBS' g₁ hg₁ T₁ G₁ hG₁ hToff₁)
      g₂ hgB₂ T₂B
      (native_metric_green_first_law_restrict (Nat.succ_pos m) B S hBS' g₂ hgB₂ hg₂ T₂ hT₂)
      (native_metric_green_symmetry_restrict B S hBS' T₂ hSym₂)
      G₂ hG₂B (native_metric_green_offDiagonal_restrict B S hBS' g₂ hg₂ T₂ G₂ hG₂ hToff₂)
      hConnB hA inter_subset_right hMetricA hGA hC hCne hCA 0 h0B hsideB.mem_closure h0C
  obtain ⟨ha,hP₁,hP₂,h₁B,h₂B,hAvoid₁,hAvoid₂,ht,hpoint,hComp₁,hComp₂,
    he₁,hi₁,he₂,hi₂,hmet₁,hmet₂,hcoord₁,hcoord₂,hfamily₁,hfamily₂,
    hLI,hSpan,hO,hOTarget,hcl,hInverse,hSources⟩ := hData
  have hknown : A ∩ (e₁.source ∩ e₂.source) = W ∩ (e₁.source ∩ e₂.source) := by
    ext x
    constructor
    · intro hx
      exact ⟨hx.1.1,hx.2⟩
    · intro hx
      exact ⟨⟨hx.1,h₁B hx.2.1⟩,hx.2⟩
  refine ⟨q,r,hr,hCompact,(fun x hx => (hClosed hx).1),h0Closed,
    k,a,c,ℓ,b,e₁,e₂,?_,?_,hJets⟩
  · refine ⟨ha,hP₁,hP₂,h₁B.trans hBS,h₂B.trans hBS,hAvoid₁,hAvoid₂,
      ht,hpoint,hComp₁,hComp₂,he₁,hi₁,he₂,hi₂,hmet₁,hmet₂,hcoord₁,hcoord₂,
      hfamily₁,hfamily₂,hLI,hSpan,?_⟩
    have hOverlap :
        let O := e₁ '' (A ∩ (e₁.source ∩ e₂.source))
        IsOpen O ∧ O ⊆ e₁.target ∩ e₂.target ∧ e₁ 0 ∈ closure O ∧
        EqOn e₁.symm e₂.symm O ∧
        ∀ d : Fin k → ℝ,EqOn
          (finiteScalarFamily (fun j y => G₁ (y,(a j : Y))) d ∘ e₁.symm)
          (finiteScalarFamily (fun j y => G₂ (y,(a j : Y))) d ∘ e₂.symm) O :=
      ⟨hO,hOTarget,hcl,hInverse,hSources⟩
    simpa only [hknown] using hOverlap
  · simpa only [hknown] using hMatch

end WeightedCalderon.DistributionRegularity
end
