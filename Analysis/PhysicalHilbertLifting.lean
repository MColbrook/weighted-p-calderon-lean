module

public import GeometricDN
public import PDE.Spaces.Sobolev.GraphSpace.Operators.Restriction
public import PDE.Spaces.Sobolev.Calculus.Product.HigherOrderOperator

/-!
# Actual physical half-Sobolev lifts and compact real cutoffs

BoundaryData D 2 is the genuine physical W^(1/2,2) boundary graph. The compact
smooth coefficient is constructed in actual W^(1,infinity) by a global smooth
test function and genuine Sobolev restriction. The proved bounded Sobolev
product then localizes the actual bounded half-Sobolev lifting. No collar
estimate, multiplier or trace lifting is supplied as a structure field.
-/

@[expose] public section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

noncomputable section

namespace WeightedCalderon.WeakProblem

open MeasureTheory Set Filter
open scoped ENNReal Sobolev
open SobolevSpace.GraphSpace

variable {m : ℕ}

local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

def compactCutoffCoefficient (D : SmoothBoundedDomain (m + 1))
    (χ : Space (m + 1) → ℝ) (hχ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ) :
    WkpSpaceOn (m + 1) 1 ∞ (D.carrier : Set (Space (m + 1))) := by
  let φ : TestFunctionOn (m + 1) (Set.univ : Set (Space (m + 1))) :=
    ⟨⟨χ, hχ, hχc, subset_univ _⟩, subset_univ _⟩
  exact restrictCLM (n := m + 1) (k := 1) (p := ∞) D.carrier.isOpen.measurableSet (subset_univ _)
    (testFunctionToWkp (k := 1) (p := ∞) φ)

theorem compactCutoffCoefficient_base_ae (D : SmoothBoundedDomain (m + 1))
    (χ : Space (m + 1) → ℝ) (hχ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ) :
    (wkpCoordinateCLM (baseIndex (m + 1) 1) (compactCutoffCoefficient D χ hχ hχc) : Space (m + 1) → ℝ)
      =ᵐ[domainMeasure D.carrier] χ := by
  let φ : TestFunctionOn (m + 1) (Set.univ : Set (Space (m + 1))) :=
    ⟨⟨χ, hχ, hχc, subset_univ _⟩, subset_univ _⟩
  have hres := restrictCLM_apply_ae (n := m + 1) (k := 1) (p := ∞)
    D.carrier.isOpen.measurableSet (subset_univ (D.carrier : Set (Space (m + 1))))
      (testFunctionToWkp (k := 1) (p := ∞) φ) (baseIndex (m + 1) 1)
  have hglobal : (((testFunctionToWkp (k := 1) (p := ∞) φ :
      WkpAmbientOn (m + 1) 1 ∞ (Set.univ : Set (Space (m + 1)))))
        (baseIndex (m + 1) 1) : Space (m + 1) → ℝ) =ᵐ[volume] χ := by
    simpa only [SobolevSpace.domainMeasure, Measure.restrict_univ, baseIndex_toList, PDE.iteratedPartialDeriv] using
      testFunctionToWkp_coordinate_ae (k := 1) (p := ∞) φ (baseIndex (m + 1) 1)
  exact hres.trans (ae_restrict_of_ae hglobal)

def sobolevExponentCast {n k : ℕ} (Ω : Set (Space n)) {P Q : ENNReal}
    [Fact (1 ≤ P)] [Fact (1 ≤ Q)] (hPQ : P = Q) :
    WkpSpaceOn n k P Ω →L[ℝ] WkpSpaceOn n k Q Ω := by
  subst Q
  exact ContinuousLinearMap.id ℝ _

/-- The actual genuine W^(1/2,2) physical boundary lifting. -/
def physicalHilbertLifting (D : SmoothBoundedDomain (m + 1)) :
    BoundaryData D 2 →L[ℝ] WkpSpaceOn (m + 1) 1 2 (D.carrier : Set (Space (m + 1))) :=
  (sobolevExponentCast (D.carrier : Set (Space (m + 1)))
    (by norm_num : ENNReal.ofReal (2 : ℝ) = (2 : ENNReal))).comp
      (boundaryLifting D (p := 2) (by norm_num))

/-- The same compact real cutoff acts in the actual interior Sobolev lift. -/
def physicalCutoffHilbertLifting (D : SmoothBoundedDomain (m + 1))
    (χ : Space (m + 1) → ℝ) (hχ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ) :
    BoundaryData D 2 →L[ℝ] WkpSpaceOn (m + 1) 1 2 (D.carrier : Set (Space (m + 1))) :=
  (SobolevSpace.GraphSpace.wkTopMultiplierCLM (n := m + 1) (k := 1) (Ω := (D.carrier : Set (Space (m + 1))))
    (by norm_num) D.carrier.isOpen (compactCutoffCoefficient D χ hχ hχc)).comp (physicalHilbertLifting D)

/-- The actual weak vector gradient of the localized physical lift. -/
def physicalCutoffGradientLifting (D : SmoothBoundedDomain (m + 1))
    (χ : Space (m + 1) → ℝ) (hχ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ) :
    BoundaryData D 2 →L[ℝ] Lp (Space (m + 1)) 2 (volume.restrict (D.carrier : Set (Space (m + 1)))) :=
  (wkpGradientCLM (n := m + 1) (p := 2) (Ω := (D.carrier : Set (Space (m + 1))))).comp
    (physicalCutoffHilbertLifting D χ hχ hχc)

end WeightedCalderon.WeakProblem

end
