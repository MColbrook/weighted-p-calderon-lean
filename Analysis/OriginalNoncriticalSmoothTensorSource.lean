module
public import OriginalNoncriticalBoundarySmoothScalar
public import ActualOriginalGradientSmoothTensorExtension
public import ActualEntireClosureNoncriticalScalarTensor
public import ActualContinuousClosedDomainAEReadout
public import WeakRepresentativeTransport

/-! ORIGINAL weak solutions construct their actual smooth noncritical
comparison tensors. One SAME C1 weak representative is selected before every
compact noncritical frontier set. The genuine original all-order PDE bootstrap
constructs its real ambient smooth scalar, then actual tensor calculus and
compact positivity construct the global SPD model matching the literal
original linearization. No smooth-solution/tensor/collar certificate is input.
For an actual continuous original gradient nonzero on the ENTIRE closure, the
second theorem constructs one ambient smooth weak representative and one
global SPD tensor equal to its original tensor on the ENTIRE closure.
Codex AI; attributed original nonlinear bootstrap, actual scalar
extension/gradient uniqueness, actual flux-derivative calculus and compact SPD
construction are reused. The ambient smooth datum lift is explicit. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory WeightedCalderon.WeakProblem
open SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity
open WeightedCalderon.ConductivityMetric
open scoped ContDiff ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩
local notation "X" => Space (m+1)

theorem exists_original_noncritical_boundary_linearized_tensor_extension
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1) (p : ℝ) (hp : 1<p)
    (γ : X → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f0 : X → ℝ) (hf0 : ContDiff ℝ ∞ f0) (u : X → ℝ) (g : X → X)
    (hu : IsWeakSolution D.carrier p γ u g)
    (ht : SameTrace D.carrier p u f0 g (gradient f0)) :
    ∃ (F : X → ℝ) (β Cu : ℝ≥0),
      0<β ∧ β<1 ∧ ContDiff ℝ 1 F ∧ HasCompactSupport F ∧
      HolderWith Cu β (fderiv ℝ F) ∧ EqOn F f0 (frontier (D.carrier : Set X)) ∧
      F=ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier]u ∧
      gradient F=ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier]g ∧
      IsWeakSolution D.carrier p γ F (gradient F) ∧
      SameTrace D.carrier p F f0 (gradient F) (gradient f0) ∧
      ContDiffOn ℝ ∞ F (closure (D.carrier : Set X)∩{x | gradient F x≠0}) ∧
      ∀ (K : Set X),IsCompact K → K⊆frontier (D.carrier : Set X) →
        (∀ x∈K,gradient F x≠0) →
        ∃ (O V : Set X) (Ψ : X → ℝ)
          (A : CalderonN.MetricField (m+1)) (c : ℝ),
          IsOpen O ∧ K⊆O ∧ O⊆{x | gradient F x≠0} ∧
          ContDiff ℝ ∞ Ψ ∧ HasCompactSupport Ψ ∧
          tsupport Ψ⊆{x | gradient F x≠0} ∧
          EqOn Ψ F (closure (D.carrier : Set X)∩O) ∧
          EqOn (gradient Ψ) (gradient F) (closure (D.carrier : Set X)∩O) ∧
          (∀ x∈O,gradient Ψ x≠0) ∧
          IsOpen V ∧ K⊆V ∧ V⊆O ∧ CalderonN.SmoothMetric univ A ∧
          EqOn A (linearizedConductivity p γ (gradient F))
            (closure (D.carrier : Set X)∩V) ∧
          0<c ∧
          (∀ x∈(D.carrier : Set X),MatrixEllipticLowerBound (A x) c) ∧
          (∀ k : ℕ,SobolevSpace.Boundary.HasContDiffGraphBoundary k
            (D.carrier : Set X)) ∧
          ∀ (k : ℕ) (i j : Fin (m+1)),ContDiffUpToBoundary k
            (fun x => A x i j) (D.carrier : Set X) := by
  obtain ⟨F,β,Cu,hβ,hβ1,hF,hFc,hDF,hFace,hFu,hFg,hWeak,hTrace,hRelative,hCollar⟩ :=
    exists_original_noncritical_boundary_smooth_scalar_representative
      D hn p hp γ hγ f0 hf0 u g hu ht
  refine ⟨F,β,Cu,hβ,hβ1,hF,hFc,hDF,hFace,hFu,hFg,hWeak,hTrace,hRelative,?_⟩
  intro K hK hKF hKN
  obtain ⟨O,Ψ,hO,hKO,hOReg,hΨ,hΨc,hΨReg,hEq,hGradient,hNoncritical⟩ :=
    hCollar K hK hKF hKN
  obtain ⟨V,A,c,hV,hKV,hVO,hA,hMatch,hc,hEll,hGraph,hData⟩ :=
    exists_actual_global_linearized_tensor_near_compact_original_gradient
      D p hp γ hγ (gradient F) Ψ hΨ O hO hNoncritical hGradient K hK
        (hKF.trans frontier_subset_closure) hKO
  exact ⟨O,V,Ψ,A,c,hO,hKO,hOReg,hΨ,hΨc,hΨReg,hEq,hGradient,hNoncritical,
    hV,hKV,hVO,hA,hMatch,hc,hEll,hGraph,hData⟩

theorem exists_original_everywhere_noncritical_smooth_scalar_and_tensor
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1) (p : ℝ) (hp : 1<p)
    (γ : X → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f0 : X → ℝ) (hf0 : ContDiff ℝ ∞ f0) (u : X → ℝ) (g : X → X)
    (hu : IsWeakSolution D.carrier p γ u g)
    (ht : SameTrace D.carrier p u f0 g (gradient f0))
    (hg : ContinuousOn g (closure (D.carrier : Set X)))
    (hNoncritical : ∀ x∈closure (D.carrier : Set X),g x≠0) :
    ∃ (Ψ : X → ℝ) (O : Set X)
      (A : CalderonN.MetricField (m+1)) (c : ℝ),
      ContDiff ℝ ∞ Ψ ∧ HasCompactSupport Ψ ∧
      EqOn Ψ f0 (frontier (D.carrier : Set X)) ∧
      EqOn (gradient Ψ) g (closure (D.carrier : Set X)) ∧
      Ψ=ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier]u ∧
      gradient Ψ=ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier]g ∧
      IsWeakSolution D.carrier p γ Ψ (gradient Ψ) ∧
      SameTrace D.carrier p Ψ f0 (gradient Ψ) (gradient f0) ∧
      IsOpen O ∧ closure (D.carrier : Set X)⊆O ∧
      (∀ x∈O,gradient Ψ x≠0) ∧
      CalderonN.SmoothMetric univ A ∧
      EqOn A (linearizedConductivity p γ g) (closure (D.carrier : Set X)) ∧
      0<c ∧
      (∀ x∈(D.carrier : Set X),MatrixEllipticLowerBound (A x) c) ∧
      (∀ k : ℕ,SobolevSpace.Boundary.HasContDiffGraphBoundary k
        (D.carrier : Set X)) ∧
      ∀ (k : ℕ) (i j : Fin (m+1)),ContDiffUpToBoundary k
        (fun x => A x i j) (D.carrier : Set X) := by
  obtain ⟨F,β,Cu,hβ,hβ1,hF,hFc,hDF,hFace,hFu,hFg,hWeak,hTrace,hRelative,hCollar⟩ :=
    exists_original_noncritical_boundary_smooth_scalar_representative
      D hn p hp γ hγ f0 hf0 u g hu ht
  have hFgClosed : EqOn (gradient F) g (closure (D.carrier : Set X)) :=
    actual_closed_gradient_representative_eq_of_interior_ae
      (D.carrier : Set X) D.carrier.isOpen F hF g hg hFg
  have hNonF : ∀ x∈closure (D.carrier : Set X),gradient F x≠0 := by
    intro x hx
    rw [hFgClosed hx]
    exact hNoncritical x hx
  have hFull : ContDiffOn ℝ ∞ F (closure (D.carrier : Set X)) :=
    hRelative.mono (fun x hx => ⟨hx,hNonF x hx⟩)
  obtain ⟨O,V,Ψ,A,c,hO,hClosureO,hΨ,hΨc,hΨF,hGradient,hNon,hV,hClosureV,hVO,
      hA,hMatch,hc,hEll,hGraph,hData⟩ :=
    exists_actual_global_linearized_tensor_on_entire_original_closure
      D p hp γ hγ F hF hFull hNonF
  have hΨgClosed : EqOn (gradient Ψ) g (closure (D.carrier : Set X)) :=
    fun x hx => (hGradient hx).trans (hFgClosed hx)
  have hΨFae : Ψ=ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier]F := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact hΨF (subset_closure hx)
  have hΨu := hΨFae.trans hFu
  have hΨg : gradient Ψ=ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier]g := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact hΨgClosed (subset_closure hx)
  have hTensor : EqOn A (linearizedConductivity p γ g)
      (closure (D.carrier : Set X)) := by
    intro x hx
    rw [hMatch hx]
    ext i j
    change fluxDerivative p (γ x) (gradient F x)
        (EuclideanSpace.single j (1 : ℝ)) i =
      fluxDerivative p (γ x) (g x) (EuclideanSpace.single j (1 : ℝ)) i
    rw [hFgClosed hx]
  exact ⟨Ψ,O,A,c,hΨ,hΨc,
    (fun x hx => (hΨF (frontier_subset_closure hx)).trans (hFace hx)),
    hΨgClosed,hΨu,hΨg,
    original_weak_solution_congr_ae hΨu.symm hΨg.symm hu,
    original_sameTrace_congr_ae hΨu.symm hΨg.symm ht,
    hO,hClosureO,hNon,hA,hTensor,hc,hEll,hGraph,hData⟩

end WeightedCalderon.CriticalRegularity
