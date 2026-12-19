module

public import FractionalTraceOperator
public import PhysicalQuadraticMinimum
public import PDE.Spaces.Sobolev.GraphSpace.Operators.ExponentRestriction

/-!
# Actual physical half-Sobolev directions in the singular nonlinear trace space

Finite-volume exponent restriction preserves every actual weak derivative.
The real compact cutoff and the physical H1 lift therefore define a genuine
bounded map H^(1/2)(boundary) to W^(1-1/p,p)(boundary) for p<2. Its actual
Lp gradient is precisely the finite-energy localized gradient already used
in the physical quadratic form. No boundary embedding is assumed.
-/

@[expose] public section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WeightedCalderon.WeakProblem

open MeasureTheory Filter Set
open scoped ENNReal Sobolev
open SobolevSpace.GraphSpace SobolevSpace.Trace.C1

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)} {P Q : ENNReal}
  [Fact (1 ≤ P)] [Fact (1 ≤ Q)]
  [IsFiniteMeasure (volume.restrict (Ω : Set (Space n)))]

theorem lowerExponent_gradient_ae (hPQ : P ≤ Q)
    (U : WkpSpaceOn n 1 Q (Ω : Set (Space n))) :
    (wkpGradientCLM (lowerExponentOfFiniteMeasureCLM hPQ U) : Space n → Space n)
      =ᵐ[domainMeasure Ω] (wkpGradientCLM U : Space n → Space n) := by
  have hrows : ∀ᵐ x ∂domainMeasure Ω, ∀ i : Fin n,
      (wkpCoordinateCLM (singleDerivIndex n i) (lowerExponentOfFiniteMeasureCLM hPQ U) : Space n → ℝ) x =
        (wkpCoordinateCLM (singleDerivIndex n i) U : Space n → ℝ) x := by
    apply ae_all_iff.mpr
    intro i
    exact lowerExponentOfFiniteMeasure_apply_ae hPQ U (singleDerivIndex n i)
  filter_upwards [hrows, wkpGradientCLM_apply_ae (lowerExponentOfFiniteMeasureCLM hPQ U),
    wkpGradientCLM_apply_ae U] with x hrow hx hy
  ext i
  exact (hx i).trans ((hrow i).trans (hy i).symm)

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

/-- Actual bounded H1 to W1p restriction after the same compact real cutoff. -/
def physicalLowerCutoffLift (D : SmoothBoundedDomain (m + 1)) (hp2 : p < 2)
    (χ : Space (m + 1) → ℝ)
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ) :
    BoundaryData D 2 →L[ℝ] WkpSpaceOn (m + 1) 1 (ENNReal.ofReal p) (D.carrier : Set (Space (m + 1))) :=
  let _ : IsFiniteMeasure (volume.restrict (D.carrier : Set (Space (m + 1)))) := D.domainMeasure_finite
  (lowerExponentOfFiniteMeasureCLM (p := (2 : ENNReal)) (q := ENNReal.ofReal p)
    (by simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hp2.le)).comp
      (physicalCutoffHilbertLifting D χ hχ hχc)

/-- Genuine bounded physical fractional-boundary direction at exponent p. -/
def physicalBoundaryDirectionLp (D : SmoothBoundedDomain (m + 1)) (hp : 1 < p) (hp2 : p < 2)
    (χ : Space (m + 1) → ℝ)
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ) :
    BoundaryData D 2 →L[ℝ] BoundaryData D p :=
  let _ := D.geometricAtlas
  (BoundaryFractional.fractionalTraceOperator p hp).comp (physicalLowerCutoffLift D hp2 χ hχ hχc)

theorem physicalLowerCutoffLift_gradient_ae (D : SmoothBoundedDomain (m + 1)) (hp2 : p < 2)
    (χ : Space (m + 1) → ℝ)
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ)
    (F : BoundaryData D 2) :
    (wkpGradientCLM (physicalLowerCutoffLift D hp2 χ hχ hχc F) : Space (m + 1) → Space (m + 1))
      =ᵐ[domainMeasure D.carrier] (physicalCutoffGradientLifting D χ hχ hχc F : Space (m + 1) → Space (m + 1)) := by
  let _ : IsFiniteMeasure (volume.restrict (D.carrier : Set (Space (m + 1)))) := D.domainMeasure_finite
  exact lowerExponent_gradient_ae (Ω := D.carrier)
    (by simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hp2.le)
      (physicalCutoffHilbertLifting D χ hχ hχc F)

theorem physicalBoundaryDirectionLp_trace (D : SmoothBoundedDomain (m + 1)) (hp : 1 < p) (hp2 : p < 2)
    (χ : Space (m + 1) → ℝ)
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ)
    (F : BoundaryData D 2) :
    geometricTrace D (atlasSobolev_memW1p (physicalLowerCutoffLift D hp2 χ hχ hχc F)) =
      boundaryValue D (physicalBoundaryDirectionLp D hp hp2 χ hχ hχc F) := by
  let _ := D.geometricAtlas
  change traceLp p (atlasSobolev_memW1p (physicalLowerCutoffLift D hp2 χ hχ hχc F)).toAtlasSobolev =
    BoundaryFractional.physicalValue p
      (BoundaryFractional.fractionalTraceOperator p hp (physicalLowerCutoffLift D hp2 χ hχ hχc F))
  rw [atlasSobolev_roundTrip, BoundaryFractional.physicalValue_fractionalTraceOperator]

theorem physicalLowerCutoffLift_gradientLp (D : SmoothBoundedDomain (m + 1)) (hp2 : p < 2)
    (χ : Space (m + 1) → ℝ)
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ)
    (F : BoundaryData D 2) :
    (atlasSobolev_memW1p (physicalLowerCutoffLift D hp2 χ hχ hχc F)).gradient_memLp.toLp
      (atlasGradient (physicalLowerCutoffLift D hp2 χ hχ hχc F)) =
        physicalCutoffGradientLp D hp2 χ hχ hχc F := by
  apply Lp.ext
  filter_upwards [(atlasSobolev_memW1p (physicalLowerCutoffLift D hp2 χ hχ hχc F)).gradient_memLp.coeFn_toLp,
    physicalLowerCutoffLift_gradient_ae D hp2 χ hχ hχc F,
    coeFn_physicalLpOfL2 D hp2 (physicalCutoffGradientLifting D χ hχ hχc F)] with x hx hgradx hGx
  exact hx.trans (hgradx.trans hGx.symm)

end WeightedCalderon.WeakProblem

end
