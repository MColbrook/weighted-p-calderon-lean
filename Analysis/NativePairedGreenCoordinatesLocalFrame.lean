module
public import BareGreenLocalMetricExtension

public import NativePairedGreenCoordinatesGeometry
public import NativePairedGreenCoordinatesContact

/-! Source paired-coordinate corollary, common harmonic-coordinate part: the original native distribution Green data and a genuine smooth known side CONSTRUCT a compact separated pole ball, same finite poles/coefficients, both smooth harmonic families and equal complete second jets at the frontier. The first-side Hessians form a full independent trace-free basis. Connectedness and pole-cap geometry are constructed on a true local ball, and are not extra hypotheses. Codex AI; its checked native restriction/frame proofs and root's checked closure-jet calculus are reused with attribution. -/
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

theorem native_local_paired_harmonic_hessian_frame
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
    (hCoord₁ : HarmonicCoordinates (S : Set Y) g₁)
    (hGreen : EqOn G₁ G₂ (OffDiagonal W)) :
    ∃ (q : Y) (r : ℝ), 0 < r ∧ IsCompact (closedBall q r) ∧
      closedBall q r ⊆ W ∧ (0 : Y) ∉ closedBall q r ∧
    ∃ (k : ℕ) (a : Fin k → ball q r) (ℓ : ℕ) (b : Fin ℓ → (Fin k → ℝ)) (V : Set Y),
      IsOpen V ∧ (0 : Y) ∈ V ∧ Function.Injective a ∧ V ⊆ (S : Set Y) ∧
      (∀ x ∈ V,∀ i,x ≠ (a i : Y)) ∧
      (∀ i,Harmonic V g₁
        (finiteScalarFamily (fun j x => G₁ (x,(a j : Y))) (b i))) ∧
      (∀ i,Harmonic V g₂
        (finiteScalarFamily (fun j x => G₂ (x,(a j : Y))) (b i))) ∧
      (∀ i,EqOn
        (finiteScalarFamily (fun j x => G₁ (x,(a j : Y))) (b i))
        (finiteScalarFamily (fun j x => G₂ (x,(a j : Y))) (b i)) (W ∩ V)) ∧
      LinearIndependent ℝ (fun i => hessian
        (finiteScalarFamily (fun j x => G₁ (x,(a j : Y))) (b i)) 0) ∧
      (∀ H : Mat (m+1),
        H ∈ Submodule.span ℝ (range fun i => hessian
          (finiteScalarFamily (fun j x => G₁ (x,(a j : Y))) (b i)) 0) ↔
          H.transpose = H ∧ ((g₁ 0)⁻¹ * H).trace = 0) ∧
      (∀ i,
        finiteScalarFamily (fun j x => G₁ (x,(a j : Y))) (b i) 0 =
          finiteScalarFamily (fun j x => G₂ (x,(a j : Y))) (b i) 0 ∧
        fderiv ℝ (finiteScalarFamily (fun j x => G₁ (x,(a j : Y))) (b i)) 0 =
          fderiv ℝ (finiteScalarFamily (fun j x => G₂ (x,(a j : Y))) (b i)) 0 ∧
        hessian (finiteScalarFamily (fun j x => G₁ (x,(a j : Y))) (b i)) 0 =
          hessian (finiteScalarFamily (fun j x => G₂ (x,(a j : Y))) (b i)) 0) := by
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
  obtain ⟨q,r,hr,hCompact,hClosed,h0Closed⟩ :=
    exists_known_side_compact_pole_ball hA hsideB
  let C : Set Y := ball q r
  have hC : IsOpen C := isOpen_ball
  have hCne : C.Nonempty := Metric.nonempty_ball.mpr hr
  have hCA : C ⊆ A := ball_subset_closedBall.trans hClosed
  have h0C : (0 : Y) ∉ C := fun hx => h0Closed (ball_subset_closedBall hx)
  obtain ⟨k,a,ℓ,b,V,hV,h0V,ha,hVB,hAvoid,hH₁,hH₂,hPairs,hLI,hSpan,hJets⟩ :=
    exists_native_common_harmonic_hessian_frame_with_contact_jets hn
      B g₁ hgB₁ T₁B
      (native_metric_green_first_law_restrict (Nat.succ_pos m) B S hBS' g₁ hgB₁ hg₁ T₁ hT₁)
      (native_metric_green_symmetry_restrict B S hBS' T₁ hSym₁)
      G₁ hG₁B (native_metric_green_offDiagonal_restrict B S hBS' g₁ hg₁ T₁ G₁ hG₁ hToff₁)
      g₂ hgB₂ T₂B
      (native_metric_green_first_law_restrict (Nat.succ_pos m) B S hBS' g₂ hgB₂ hg₂ T₂ hT₂)
      (native_metric_green_symmetry_restrict B S hBS' T₂ hSym₂)
      G₂ hG₂B (native_metric_green_offDiagonal_restrict B S hBS' g₂ hg₂ T₂ G₂ hG₂ hToff₂)
      hConnB h0B (W := A) (U := C) hA hsideB.mem_closure inter_subset_right
      hcB₁ hGA hC hCne hCA h0C
  refine ⟨q,r,hr,hCompact,(fun x hx => (hClosed hx).1),h0Closed,
    k,a,ℓ,b,V,hV,h0V,ha,hVB.trans hBS,hAvoid,hH₁,hH₂,?_,hLI,hSpan,hJets⟩
  intro i x hx
  exact hPairs i ⟨⟨hx.1,hVB hx.2⟩,hx.2⟩

end WeightedCalderon.DistributionRegularity
end
