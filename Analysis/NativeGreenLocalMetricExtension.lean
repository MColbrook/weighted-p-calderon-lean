module
public import NativeGreenDistributionRestriction
public import NativeCommonHarmonicHessianFrame
public import BareGreenLocalMetricExtension
public import AnnularCheckedLocalExtension

/-! Actual local continuation from the original native DISTRIBUTION Green data.
The paired finite Hessian frame and connected ball are constructed internally.
The annular cutoff identity is derived from the native distribution itself.
There is no column-L1, GreenGerm, source/inverse, frame or continuation premise.
Codex AI adapts root's actual bare common-harmonic
assembly; root's proved annular coercivity assembly and attributed pinned
OpenAICalderon BSD-3-Clause geometry/coercivity proofs are reused. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace Filter Metric
open CalderonN WeightedCalderon.GreenSource
open scoped ENNReal Sobolev ContDiff Distributions Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3600000
variable {m : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin (m+1))

theorem native_green_local_metric_extension_common_harmonic
    (hn : 3 ≤ m+1)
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
    (hCoord₁ : HarmonicCoordinates (S : Set Y) g₁)
    (hCoord₂ : HarmonicCoordinates (S : Set Y) g₂)
    (hMetric : EqOn g₁ g₂ W) (hGreen : EqOn G₁ G₂ (OffDiagonal W)) :
    ∃ r > 0, ball (0 : Y) r ⊆ (S : Set Y) ∧ EqOn g₁ g₂ (ball 0 r) := by
  classical
  by_cases h0W : (0 : Y) ∈ W
  · obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hW 0 h0W
    exact ⟨r,hr,hball.trans hWS,fun x hx => hMetric (hball hx)⟩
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
  have h0A : (0 : Y) ∉ A := fun hx => h0W hx.1
  have hgB₁ : SmoothMetric (B : Set Y) g₁ :=
    ⟨fun i j => (hg₁.1 i j).mono hBS,fun x hx => hg₁.2 x (hBS hx)⟩
  have hgB₂ : SmoothMetric (B : Set Y) g₂ :=
    ⟨fun i j => (hg₂.1 i j).mono hBS,fun x hx => hg₂.2 x (hBS hx)⟩
  have hcB₁ : HarmonicCoordinates (B : Set Y) g₁ :=
    fun i => ⟨(hCoord₁ i).1.mono hBS,fun x hx => (hCoord₁ i).2 x (hBS hx)⟩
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
  obtain ⟨k,a,ℓ,b,V,hV,h0V,ha,hVB,hAvoid,hH₁,hH₂,hPairs,hLI,hSpan⟩ :=
    exists_nativeGreen_common_harmonic_hessian_frame_zero (by omega)
      B g₁ hgB₁ T₁B
      (native_metric_green_first_law_restrict (Nat.succ_pos m) B S hBS' g₁ hgB₁ hg₁ T₁ hT₁)
      (native_metric_green_symmetry_restrict B S hBS' T₁ hSym₁)
      G₁ hG₁B (native_metric_green_offDiagonal_restrict B S hBS' g₁ hg₁ T₁ G₁ hG₁ hToff₁)
      g₂ hgB₂ T₂B
      (native_metric_green_first_law_restrict (Nat.succ_pos m) B S hBS' g₂ hgB₂ hg₂ T₂ hT₂)
      (native_metric_green_symmetry_restrict B S hBS' T₂ hSym₂)
      G₂ hG₂B (native_metric_green_offDiagonal_restrict B S hBS' g₂ hg₂ T₂ G₂ hG₂ hToff₂)
      hConnB h0B (W := A) (U := A) inter_subset_right hcB₁ hGA hA hAne Subset.rfl h0A
  have hVS : V ⊆ (S : Set Y) := hVB.trans hBS
  have hgV₁ : SmoothMetric V g₁ :=
    ⟨fun i j => (hg₁.1 i j).mono hVS,fun x hx => hg₁.2 x (hVS hx)⟩
  have hgV₂ : SmoothMetric V g₂ :=
    ⟨fun i j => (hg₂.1 i j).mono hVS,fun x hx => hg₂.2 x (hVS hx)⟩
  have hcV₁ : HarmonicCoordinates V g₁ :=
    fun i => ⟨(hCoord₁ i).1.mono hVS,fun x hx => (hCoord₁ i).2 x (hVS hx)⟩
  have hcV₂ : HarmonicCoordinates V g₂ :=
    fun i => ⟨(hCoord₂ i).1.mono hVS,fun x hx => (hCoord₂ i).2 x (hVS hx)⟩
  have hAnn₁ := AnnularGreenGerm.of_native (Nat.succ_pos m) S g₁ hg₁ T₁ hT₁ hSym₁ G₁ hG₁ hToff₁
  have hAnn₂ := AnnularGreenGerm.of_native (Nat.succ_pos m) S g₂ hg₂ T₂ hT₂ hSym₂ G₂ hG₂ hToff₂
  have hGV₁ : AnnularGreenGerm V g₁ G₁ :=
    hAnn₁.restrict_congr_metric S.isOpen hV hVS hg₁ (fun _ _ => rfl)
  have hGV₂ : AnnularGreenGerm V g₂ G₂ :=
    hAnn₂.restrict_congr_metric S.isOpen hV hVS hg₂ (fun _ _ => rfl)
  have hsideV : ContainsSmoothSide V (A ∩ V) :=
    containsSmoothSide_inter_neighborhood hsideB hV h0V
  obtain ⟨r,hr,hrV,hEq⟩ := WeightedCalderon.GreenSource.localMetricExtension hn
    hV (hA.inter hV) inter_subset_right hsideV hgV₁ hgV₂ hcV₁ hcV₂ hGV₁ hGV₂
    (fun x hx => hMetric hx.1.1)
    (fun p hp => hGreen ⟨hp.1.1.1,hp.2.1.1.1,hp.2.2⟩)
    hH₁ hH₂ hPairs hSpan
  exact ⟨r,hr,hrV.trans hVS,hEq⟩

end WeightedCalderon.DistributionRegularity
end
