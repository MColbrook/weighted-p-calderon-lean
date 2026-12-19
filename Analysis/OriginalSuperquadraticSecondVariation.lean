module
public import OriginalVariationBackground
/-! ORIGINAL smooth-data second reduced-energy theorem, p>2.
The same source-derived C1/noncritical-smooth scalar is fixed before ALL
boundary directions, lifts and localizers. The literal weighted closure,
unique affine minimum, two-sided actual nonlinear-DN quotient, every
genuine H1 lift and every same-cutoff bounded symmetric physical H1/2
form are retained. Codex AI; the actual source regularity, variational,
trace, Hilbert minimum and polarization proofs are reused with attribution.
No nonlinear regularity or minimizer certificate is an input. -/
@[expose] public noncomputable section
namespace WeightedCalderon.WeakProblem
open EllipticPdes MeasureTheory Set Filter SobolevSpace.GraphSpace
open WeightedCalderon.SuperquadraticSource
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩
local notation "X" => Space (m+1)

theorem exists_original_superquadratic_second_reduced_energy_variation
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1) (hp : 2<p)
    (γ : X → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f0 : X → ℝ) (hf0 : ContDiff ℝ ∞ f0)
    (u0 : X → ℝ) (a0 : X → X) (hu0 : IsWeakSolution D.carrier p γ u0 a0)
    (ht0 : SameTrace D.carrier p u0 f0 a0 (gradient f0))
    (F : BoundaryData D p) (hF : geometricTrace D hu0.2.1=boundaryValue D F) :
    ∃ (w : X → ℝ) (hu : IsWeakSolution D.carrier p γ w (gradient w))
      (ha : ContinuousOn (gradient w) (closure (D.carrier : Set X))),
      ContDiff ℝ 1 w ∧ HasCompactSupport w ∧
      EqOn w f0 (frontier (D.carrier : Set X)) ∧
      w=ᵐ[domainMeasure D.carrier]u0 ∧
      gradient w=ᵐ[domainMeasure D.carrier]a0 ∧
      ContDiffOn ℝ ∞ w (closure (D.carrier : Set X)∩{x | gradient w x≠0}) ∧
      let a := gradient w
      let b := actualContinuousSourceBounds D p γ a hγ ha
      let C := coefficientBound D hγ
      let hC := coefficientBound_nonneg D hγ
      let hLo := smoothWeight_nonneg_ae D hγ
      let hHi := coefficientBound_upper D hγ
      let hBound := actualContinuousSourceBounds_radius_ae D γ a hγ ha
      let M := WeightedCompletion.weightedGradientClosure
        (μ := (volume : Measure X)) (Ω := (D.carrier : Set X))
        C hp hC γ a hγ.aestronglyMeasurable hLo hHi hu.2.1.gradient_memLp
      let T := tensorSqrtLp (μ := volume.restrict (D.carrier : Set X))
        C hp hC γ a hγ.aestronglyMeasurable hLo hHi hu.2.1.gradient_memLp
      let T2 := superquadraticTensorSqrtLpTwo p C b.radius hp.le hC b.radius_pos.le γ a
        hγ.aestronglyMeasurable hu.2.1.gradient_memLp.aestronglyMeasurable hLo hHi hBound
      let Q := superquadraticPhysicalBoundaryForm D hp C b.radius hC b.radius_pos.le γ a
        hγ.aestronglyMeasurable hLo hHi hu.2.1.gradient_memLp hBound
      (
        let M₀ := M
        let T₀ := T
        let T₂₀ := T2
        let Q₀ : BoundaryData D 2 →L[ℝ] StrongDual ℝ (BoundaryData D 2) := Q
        (∀ Φ Ψ : BoundaryData D 2, Q₀ Φ Ψ = Q₀ Ψ Φ) ∧
        (∀ Φ : BoundaryData D 2, 0 ≤ Q₀ Φ Φ) ∧
        (∀ Φ Ψ : BoundaryData D 2,
          Q₀ Φ Ψ = (Q₀ (Φ+Ψ) (Φ+Ψ)-Q₀ (Φ-Ψ) (Φ-Ψ))/4) ∧
        (∃ B : NNReal, ∀ Φ Ψ : BoundaryData D 2,
          |Q₀ Φ Ψ| ≤ (B : ℝ)*‖Φ‖*‖Ψ‖) ∧
        (∀ Φ Ψ : BoundaryData D 2,
          ∀ U V : H¹((D.carrier : Set (Space (m+1)))),
          physicalTraceTwo D U = physicalBoundaryValueTwo D Φ →
          physicalTraceTwo D V = physicalBoundaryValueTwo D Ψ →
          Q₀ Φ Ψ = ⟪HilbertAffine.residualProjection M₀ (T₂₀ (wkpGradientCLM U)),
            T₂₀ (wkpGradientCLM V)⟫_ℝ) ∧
        ∀ H : BoundaryData D p,
          let G := boundaryGradientLifting D hu.1 H
          let r := WeightedCompletion.affineMinimizerMap C hp hC γ a
            hγ.aestronglyMeasurable hLo hHi hu.2.1.gradient_memLp G
          Tendsto (fun t : ℝ => (2/t^2)*
            (nonlinearBoundaryEnergy D hn hu.1 γ hγ (F+t • H)-
              nonlinearBoundaryEnergy D hn hu.1 γ hγ F-
              t*nonlinearDN D hn hu.1 γ hγ F H))
            (𝓝[≠] 0)
            (𝓝 (Q₀ (physicalHigherBoundaryEmbedding D hp H)
              (physicalHigherBoundaryEmbedding D hp H))) ∧
          r-T₀ G ∈ M₀ ∧
          Q₀ (physicalHigherBoundaryEmbedding D hp H)
            (physicalHigherBoundaryEmbedding D hp H) = ‖r‖^2 ∧
          (∀ y : Lp (Space (m+1)) 2 (volume.restrict (D.carrier : Set (Space (m+1)))), y-T₀ G ∈ M₀ →
            Q₀ (physicalHigherBoundaryEmbedding D hp H)
              (physicalHigherBoundaryEmbedding D hp H) ≤ ‖y‖^2 ∧
            (‖y‖^2 = Q₀ (physicalHigherBoundaryEmbedding D hp H)
              (physicalHigherBoundaryEmbedding D hp H) ↔ y=r)) ∧
          ∀ U : H¹((D.carrier : Set (Space (m+1)))),
            physicalTraceTwo D U =
              physicalTraceTwo D (physicalHigherHilbertLift D hp H) →
            HilbertAffine.residualProjection M₀ (T₂₀ (wkpGradientCLM U)) = r
      ) ∧
      ∀ (η : X → ℝ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η),
        let Qη := superquadraticPhysicalLocalizedForm D hp C (b).radius hC
          (b).radius_pos.le γ a hγ.aestronglyMeasurable hLo hHi
          hu.2.1.gradient_memLp hBound η hη hηc
        (∀ Φ Ψ : BoundaryData D 2, Qη Φ Ψ = Qη Ψ Φ) ∧
        (∃ B : NNReal, ∀ Φ Ψ : BoundaryData D 2,
          |Qη Φ Ψ| ≤ (B : ℝ)*‖Φ‖*‖Ψ‖) ∧
        ∀ Φ Ψ : BoundaryData D 2, Qη Φ Ψ =
          Q (physicalBoundaryCutoff D η hη hηc Φ)
            (physicalBoundaryCutoff D η hη hηc Ψ) := by
  obtain ⟨w,β,Cu,hw,hweak,ha,hβ,hβ1,hwc,hH,hEq,hAE,hGAE,hTr,hReg,hLoc,hBTr⟩ :=
    exists_original_variation_background D hn hu0.1 γ hγ f0 hf0 u0 a0 hu0 ht0
  refine ⟨w,hweak,ha,hw,hwc,hEq,hAE,hGAE,hReg,?_⟩
  constructor
  · exact superquadratic_second_variation_affine_minimum D hp hγ hweak ha hn F (hBTr F hF)
  · intro η hη hηc
    exact superquadratic_every_same_cutoff_bounded_symmetric D hp hγ hweak ha η hη hηc

end WeightedCalderon.WeakProblem
