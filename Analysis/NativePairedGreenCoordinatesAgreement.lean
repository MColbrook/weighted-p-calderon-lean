module

public import NativePairedGreenCoordinates
public import PairedSourceChartAgreement

/-! Actual paired native finite-pole harmonic coordinates preserve metric and SCALAR off-diagonal kernel matching on the genuine open overlap image. Every same-coefficient family has equal values, differentials and Hessians at the contact in this common target. No nonlinear pushforward of the native distribution is claimed here; only the genuine scalar composition and metric pullback are asserted. Codex AI adapts root BarePairedGreenPoleKernelCharts and reuses its checked paired agreement calculus, with authorship disclosed. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace Filter
open CalderonN WeightedCalderon.GreenSource
open scoped ENNReal Sobolev ContDiff Distributions Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
variable {m : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin (m+1))

theorem exists_native_paired_green_coordinates_with_contact_jets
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

    (hConn : IsConnected (S : Set Y))
    {W A : Set Y} (hW : IsOpen W) (hWS : W ⊆ (S : Set Y))
    (hMetric : EqOn g₁ g₂ W)
    (hGreen : EqOn G₁ G₂ (OffDiagonal W))
    (hA : IsOpen A) (hAne : A.Nonempty) (hAW : A ⊆ W)
    (P : Y) (hP : P ∈ (S : Set Y)) (hPW : P ∈ closure W) (hPA : P ∉ A) :
    ∃ (k : ℕ) (a : Fin k → A)
      (c : Fin (m+1) → (Fin k → ℝ)) (ℓ : ℕ) (b : Fin ℓ → (Fin k → ℝ))
      (e₁ e₂ : OpenPartialHomeomorph Y Y),
      (Function.Injective a ∧ P ∈ e₁.source ∧ P ∈ e₂.source ∧
      e₁.source ⊆ (S : Set Y) ∧ e₂.source ⊆ (S : Set Y) ∧
      (∀ x ∈ e₁.source,∀ i,x ≠ (a i : Y)) ∧
      (∀ x ∈ e₂.source,∀ i,x ≠ (a i : Y)) ∧
      e₁.target = e₂.target ∧ e₁ P = e₂ P ∧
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
        (finiteScalarFamily (fun j y => G₁ (y,(a j : Y))) (b i) ∘ e₁.symm) (e₁ P)) ∧
      (∀ H : CalderonN.Mat (m+1),
        H ∈ Submodule.span ℝ (range fun i => CalderonN.hessian
          (finiteScalarFamily (fun j y => G₁ (y,(a j : Y))) (b i) ∘ e₁.symm) (e₁ P)) ↔
          H.transpose = H ∧ (((CalderonN.pullbackMetric g₁ e₁.symm) (e₁ P))⁻¹ * H).trace = 0) ∧
      (let O := e₁ '' (W ∩ (e₁.source ∩ e₂.source))
       IsOpen O ∧ O ⊆ e₁.target ∩ e₂.target ∧ e₁ P ∈ closure O ∧
       EqOn e₁.symm e₂.symm O ∧
       ∀ d : Fin k → ℝ,EqOn
         (finiteScalarFamily (fun j y => G₁ (y,(a j : Y))) d ∘ e₁.symm)
         (finiteScalarFamily (fun j y => G₂ (y,(a j : Y))) d ∘ e₂.symm) O)) ∧
      (let O := e₁ '' (W ∩ (e₁.source ∩ e₂.source))
       EqOn (pullbackMetric g₁ e₁.symm) (pullbackMetric g₂ e₂.symm) O ∧
       EqOn (fun p => G₁ (e₁.symm p.1,e₁.symm p.2))
         (fun p => G₂ (e₂.symm p.1,e₂.symm p.2)) (OffDiagonal O)) ∧
      (∀ d : Fin k → ℝ,
        (finiteScalarFamily (fun j y => G₁ (y,(a j : Y))) d ∘ e₁.symm) (e₁ P) =
          (finiteScalarFamily (fun j y => G₂ (y,(a j : Y))) d ∘ e₂.symm) (e₁ P) ∧
        fderiv ℝ (finiteScalarFamily (fun j y => G₁ (y,(a j : Y))) d ∘ e₁.symm) (e₁ P) =
          fderiv ℝ (finiteScalarFamily (fun j y => G₂ (y,(a j : Y))) d ∘ e₂.symm) (e₁ P) ∧
        hessian (finiteScalarFamily (fun j y => G₁ (y,(a j : Y))) d ∘ e₁.symm) (e₁ P) =
          hessian (finiteScalarFamily (fun j y => G₂ (y,(a j : Y))) d ∘ e₂.symm) (e₁ P)) := by
  obtain ⟨k,a,c,ℓ,b,e₁,e₂,hData⟩ :=
    exists_native_paired_finite_green_pole_hessian_charts hn
      S g₁ hg₁ T₁ hT₁ hSym₁ G₁ hG₁ hToff₁
      g₂ hg₂ T₂ hT₂ hSym₂ G₂ hG₂ hToff₂
      hConn hW hWS hGreen hA hAne hAW P hP hPW hPA
  have hDataCopy := hData
  obtain ⟨ha,hP₁,hP₂,h₁S,h₂S,hAvoid₁,hAvoid₂,ht,hpoint,hComp₁,hComp₂,
    he₁,hi₁,he₂,hi₂,hmet₁,hmet₂,hcoord₁,hcoord₂,hfamily₁,hfamily₂,
    hLI,hSpan,hO,hOTarget,hcl,hInverse,hSources⟩ := hDataCopy
  have hEqCharts : EqOn e₁ e₂ (W ∩ (e₁.source ∩ e₂.source)) := by
    intro x hx
    have hxO : e₁ x ∈ e₁ '' (W ∩ (e₁.source ∩ e₂.source)) := ⟨x,hx,rfl⟩
    have hxInv : e₂.symm (e₁ x) = x :=
      (hInverse hxO).symm.trans (e₁.left_inv hx.2.1)
    calc
      e₁ x = e₂ (e₂.symm (e₁ x)) := (e₂.right_inv (hOTarget hxO).2).symm
      _ = e₂ x := congrArg e₂ hxInv
  refine ⟨k,a,c,ℓ,b,e₁,e₂,hData,
    ⟨paired_chart_metric_agreement e₁ e₂ hW hEqCharts hMetric,
      paired_chart_green_agreement e₁ e₂ W hEqCharts hGreen⟩,?_⟩
  intro d
  have hs₁ := (hfamily₁ d).1
  have hs₂ : ContDiffOn ℝ ∞
      (finiteScalarFamily (fun j y => G₂ (y,(a j : Y))) d ∘ e₂.symm) e₁.target := by
    rw [ht]
    exact (hfamily₂ d).1
  have hPtarget : e₁ P ∈ e₁.target := e₁.map_source hP₁
  have hJet := smoothSecondJet_eq_at_closure_of_smooth_eqOn
    e₁.open_target hO hs₁ hs₂ hPtarget hcl (hSources d)
  refine ⟨eq_at_closure_of_continuousAt_eqOn hcl
    (hs₁.continuousOn.continuousAt (e₁.open_target.mem_nhds hPtarget))
    (hs₂.continuousOn.continuousAt (e₁.open_target.mem_nhds hPtarget)) (hSources d),
    fderiv_eq_at_closure_of_smooth_eqOn e₁.open_target hO
      hs₁ hs₂ hPtarget hcl (hSources d),?_⟩
  exact congrArg (fun w : CalderonPatch.ScalarSecondJet (m+1) => w.2.2.val) hJet

end WeightedCalderon.DistributionRegularity
end
