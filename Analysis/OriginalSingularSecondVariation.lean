module
public import OriginalVariationBackground
/-! ORIGINAL smooth-data singular second reduced-energy theorem.
The source constructs ONE actual C1/noncritical-smooth representative
before ALL regular collars, cutoffs, boundary directions and smooth lifts.
The literal constrained H01 space V, true affine minimum with ALL-V
comparison/uniqueness, two-sided actual nonlinear-DN quotient, conormal
pairing and bounded symmetric physical H1/2 operator are preserved.
Codex AI; attributed source regularity, singular recovery/minimum,
physical trace and Hilbert projection proofs are reused.
No nonlinear regularity, H01 admissibility or minimum certificate input. -/
@[expose] public noncomputable section
namespace WeightedCalderon.WeakProblem
open EllipticPdes MeasureTheory Set Filter TopologicalSpace SobolevSpace.GraphSpace
open WeightedCalderon.SuperquadraticSource WeightedCalderon.GreenSource
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Topology Distributions
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩
local notation "X" => Space (m+1)

theorem exists_original_singular_second_reduced_energy_variation
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1) (hp : 1<p) (hp2 : p<2)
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
      ∀ (O : Set X) (hO : IsOpen O) (δ : ℝ) (hδ : 0<δ)
        (hReg : ∀ x∈(D.carrier : Set X)∩O,δ≤‖a x‖)
        (η : X → ℝ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
        (hηO : tsupport η∩frontier (D.carrier : Set X)⊆O),
      (
        ∃ (χ : Space (m+1) → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ),
          tsupport χ ⊆ O ∧ EqOn χ η (frontier (D.carrier : Set (Space (m+1)))) ∧
          physicalBoundaryCutoff D χ hχ hχc=physicalBoundaryCutoff D η hη hηc ∧
          let Q : BoundaryData D 2 →L[ℝ] StrongDual ℝ (BoundaryData D 2) := singularPhysicalDNForm D hp hp2 hγ hu δ hδ χ hχ hχc
          (∀ Φ Ψ,Q Φ Ψ=Q Ψ Φ) ∧ (∀ Φ,0 ≤ Q Φ Φ) ∧
          (∀ Φ Ψ,Q Φ Ψ=(Q (Φ+Ψ) (Φ+Ψ)-Q (Φ-Ψ) (Φ-Ψ))/4) ∧
          (∃ B : NNReal,∀ Φ Ψ,|Q Φ Ψ| ≤ (B : ℝ)*‖Φ‖*‖Ψ‖) ∧
          ∀ Φ : BoundaryData D 2,
            Tendsto (fun t : ℝ => (2/t^2)*
              (nonlinearBoundaryEnergy D hn hp γ hγ
                  (F+t • physicalBoundaryDirectionLp D hp hp2 η hη hηc Φ)-
                nonlinearBoundaryEnergy D hn hp γ hγ F-
                t*nonlinearDN D hn hp γ hγ F (physicalBoundaryDirectionLp D hp hp2 η hη hηc Φ)))
              (𝓝[≠] 0) (𝓝 (Q Φ Φ)) ∧
            let G : Lp (Space (m+1)) (ENNReal.ofReal p) (volume.restrict (D.carrier : Set (Space (m+1)))) := physicalCutoffGradientLp D hp2 χ hχ hχc Φ
            ∃ W : H¹₀((D.carrier : Set (Space (m+1)))),
              singularH10Admissible (p := p) D γ a 0 W ∧
              singularH10Cost D γ a G W=Q Φ Φ ∧
              (∀ Y : H¹₀((D.carrier : Set (Space (m+1)))),
                singularH10Admissible (p := p) D γ a 0 Y →
                  Q Φ Φ ≤ singularH10Cost D γ a G Y) ∧
              ∀ Ψ : BoundaryData D 2,
                Integrable (fun x => ⟪G x+wkpGradientCLM W.val x,
                  fluxDerivative p (γ x) (a x)
                    (wkpGradientCLM (physicalCutoffHilbertLifting D χ hχ hχc Ψ) x)⟫_ℝ)
                  (domainMeasure D.carrier) ∧
                Q Φ Ψ=∫ x,⟪G x+wkpGradientCLM W.val x,
                  fluxDerivative p (γ x) (a x)
                    (wkpGradientCLM (physicalCutoffHilbertLifting D χ hχ hχc Ψ) x)⟫_ℝ
                  ∂domainMeasure D.carrier
      ) ∧
      (∀
        (χ : Space (m+1) → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
        (hχO : tsupport χ ⊆ O) (Φ : BoundaryData D 2)
        (φ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hφ : tsupport φ.toFun ⊆ O)
        (hTrace : physicalTraceTwo D (compactBoundaryLift D φ) =
          physicalBoundaryValueTwo D (physicalBoundaryCutoff D χ hχ hχc Φ)),
        let G := physicalLpOfL2 D hp2 (wkpGradientCLM (compactBoundaryLift D φ))
        let Q := singularPhysicalDNForm D hp hp2 hγ hu δ hδ χ hχ hχc
        ∃ W : H¹₀((D.carrier : Set (Space (m+1)))),
          singularH10Admissible (p := p) D γ a 0 W ∧
          singularH10Cost D γ a G W = Q Φ Φ ∧
          ∀ Y : H¹₀((D.carrier : Set (Space (m+1)))),
            singularH10Admissible (p := p) D γ a 0 Y →
            Q Φ Φ ≤ singularH10Cost D γ a G Y ∧
            (singularH10Cost D γ a G Y = Q Φ Φ ↔ Y=W)
      ) := by
  obtain ⟨w,β,Cu,hw,hweak,ha,hβ,hβ1,hwc,hH,hEq,hAE,hGAE,hTr,hReg,hLoc,hBTr⟩ :=
    exists_original_variation_background D hn hp γ hγ f0 hf0 u0 a0 hu0 ht0
  refine ⟨w,hweak,ha,hw,hwc,hEq,hAE,hGAE,hReg,?_⟩
  dsimp only
  intro O hO δ hδ hBand η hη hηc hηO
  constructor
  · exact exists_singular_patch_H10_second_variation
      D hn hp hp2 hγ hweak ha F (hBTr F hF) O hO δ hδ hBand η hη hηc hηO
  · intro χ hχ hχc hχO Φ φ hφ hTrace
    exact exists_singular_patch_H10_minimum_for_any_smooth_collar_lift
      D hp hp2 hγ hweak ha O δ hδ hBand χ hχ hχc hχO Φ φ hφ hTrace

end WeightedCalderon.WeakProblem
