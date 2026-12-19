module
public import BoundaryLiftNativeTensorPairing
public import SingularPhysicalConormalExtension
public import SingularSmoothPositivity

/-! Actual finite-energy singular boundary lifts supported in the TRUE
noncritical common SPD collar. Their native H1 gradient becomes an actual
Lp field; the critical-set constraint is proved from support and the
positive collar band, and literal quadratic integrability is proved from
the actual native comparison-matrix pairing. No global upper singular
tensor bound, arbitrary-H10 admissibility or critical-nullity assumption
is used. The actual L2 square-root field is constructed from that energy.
New proof assembly: Codex AI. Attributed real
lower-exponent, quadratic-field and native boundary-load proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.SingularSource
open EllipticPdes MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open scoped ENNReal InnerProductSpace Sobolev ContDiff Distributions Gradient
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
variable (D : SmoothBoundedDomain (m+1)) (hp2 : p < 2)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))

 theorem compactBoundaryLift_singular_critical
    (V : Set (Space (m+1))) (δ : ℝ) (hδ : 0 < δ)
    (hband : ∀ x ∈ (D.carrier : Set (Space (m+1))) ∩ V,δ ≤ ‖a x‖)
    (φ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hφ : tsupport φ.toFun ⊆ V) :
    ∀ᵐ x ∂domainMeasure D.carrier,a x=0 →
      physicalLpOfL2 D hp2 (wkpGradientCLM (compactBoundaryLift D φ)) x=0 := by
  filter_upwards [coeFn_physicalLpOfL2 D hp2 (wkpGradientCLM (compactBoundaryLift D φ)),
    compactBoundaryLift_gradient_ae D φ,ae_restrict_mem D.carrier.isOpen.measurableSet]
      with x hb hg hx hax
  rw [hb,hg]
  have hs : x ∉ tsupport φ.toFun := by
    intro hs
    have hl := hband x ⟨hx,hφ hs⟩
    rw [hax,norm_zero] at hl
    exact (not_le_of_gt hδ) hl
  rw [gradient,fderiv_of_notMem_tsupport ℝ hs,map_zero]

 theorem compactBoundaryLift_singular_quadratic_integrable
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
    (V : Set (Space (m+1)))
    (hGmatch : ∀ x ∈ (D.carrier : Set (Space (m+1))) ∩ V,∀ i j : Fin (m+1),
      G x i j=fluxDerivative p (γ x) (a x) (EuclideanSpace.single j (1 : ℝ)) i)
    (φ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hφ : tsupport φ.toFun ⊆ V) :
    Integrable (fun x =>
      ⟪physicalLpOfL2 D hp2 (wkpGradientCLM (compactBoundaryLift D φ)) x,
        fluxDerivative p (γ x) (a x)
          (physicalLpOfL2 D hp2 (wkpGradientCLM (compactBoundaryLift D φ)) x)⟫_ℝ)
        (domainMeasure D.carrier) := by
  have h := (compactBoundaryLift_native_DJ_pairing D p γ a G hG V hGmatch φ hφ
    (compactBoundaryLift D φ)).1
  apply h.congr
  filter_upwards [coeFn_physicalLpOfL2 D hp2 (wkpGradientCLM (compactBoundaryLift D φ))] with x hx
  rw [hx]
  exact real_inner_comm _ _

 theorem compactBoundaryLift_singular_admissible
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
    (V : Set (Space (m+1)))
    (hGmatch : ∀ x ∈ (D.carrier : Set (Space (m+1))) ∩ V,∀ i j : Fin (m+1),
      G x i j=fluxDerivative p (γ x) (a x) (EuclideanSpace.single j (1 : ℝ)) i)
    (δ : ℝ) (hδ : 0 < δ)
    (hband : ∀ x ∈ (D.carrier : Set (Space (m+1))) ∩ V,δ ≤ ‖a x‖)
    (φ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hφ : tsupport φ.toFun ⊆ V) :
    SingularRecovery.IsAdmissible γ a (physicalLpOfL2 D hp2 (wkpGradientCLM (compactBoundaryLift D φ)))
      (0 : W1p0 (ENNReal.ofReal p) volume (D.carrier : Set (Space (m+1)))) := by
  simpa only [SingularRecovery.IsAdmissible,map_zero,add_zero,WeakProblem.domainMeasure] using
    And.intro (compactBoundaryLift_singular_critical D hp2 a V δ hδ hband φ hφ)
      (compactBoundaryLift_singular_quadratic_integrable D hp2 γ a G hG V hGmatch φ hφ)

 def singularBoundaryLiftField (hp : 1 < p)
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (ham : AEStronglyMeasurable a (domainMeasure D.carrier))
    (hγnonneg : ∀ᵐ x ∂domainMeasure D.carrier,0 ≤ γ x)
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
    (V : Set (Space (m+1)))
    (hGmatch : ∀ x ∈ (D.carrier : Set (Space (m+1))) ∩ V,∀ i j : Fin (m+1),
      G x i j=fluxDerivative p (γ x) (a x) (EuclideanSpace.single j (1 : ℝ)) i)
    (φ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hφ : tsupport φ.toFun ⊆ V) :
    Lp (Space (m+1)) 2 (domainMeasure D.carrier) :=
  SingularCompletion.quadraticField hp γ a hγm ham hγnonneg
    (physicalLpOfL2 D hp2 (wkpGradientCLM (compactBoundaryLift D φ)))
    (compactBoundaryLift_singular_quadratic_integrable D hp2 γ a G hG V hGmatch φ hφ)

 theorem singularBoundaryLiftField_ae (hp : 1 < p)
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (ham : AEStronglyMeasurable a (domainMeasure D.carrier))
    (hγnonneg : ∀ᵐ x ∂domainMeasure D.carrier,0 ≤ γ x)
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
    (V : Set (Space (m+1)))
    (hGmatch : ∀ x ∈ (D.carrier : Set (Space (m+1))) ∩ V,∀ i j : Fin (m+1),
      G x i j=fluxDerivative p (γ x) (a x) (EuclideanSpace.single j (1 : ℝ)) i)
    (φ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hφ : tsupport φ.toFun ⊆ V) :
    (singularBoundaryLiftField D hp2 γ a hp hγm ham hγnonneg G hG V hGmatch φ hφ : Space (m+1) → Space (m+1))
      =ᵐ[domainMeasure D.carrier] fun x =>
        tensorSqrt p (γ x) (a x) (wkpGradientCLM (compactBoundaryLift D φ) x) := by
  have h := SingularCompletion.coeFn_quadraticField hp γ a hγm ham hγnonneg
    (physicalLpOfL2 D hp2 (wkpGradientCLM (compactBoundaryLift D φ)))
    (compactBoundaryLift_singular_quadratic_integrable D hp2 γ a G hG V hGmatch φ hφ)
  filter_upwards [h,coeFn_physicalLpOfL2 D hp2 (wkpGradientCLM (compactBoundaryLift D φ))] with x hx hb
  exact hx.trans (congrArg (fun b => tensorSqrt p (γ x) (a x) b) hb)

end WeightedCalderon.SingularSource
