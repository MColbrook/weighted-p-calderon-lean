module
public import ActualNativeNormalFluxClassicalScalar
public import ActualFiniteClosedGradientScalarExtension

/-! GENUINE higher-order normal-flux scalar from the ORIGINAL LOCAL native
weak divergence equation. The missing normal derivative is RECOVERED as
-f minus the tangent diagonal divergence; all tangent rows belong to the
SAME actual H1 flux. Only an actual Ck,alpha VECTOR reading of this explicit
recovered weak gradient is assumed. It is not assumed to be any scalar
gradient outside the core. True weak-to-classical reconstruction and
closed-halfspace derivative passage construct one compact C(k+1),alpha
SCALAR with matching actual gradient and the SAME exponent.
Codex AI; attributed actual native weak row recovery,
Mathlib continuous closed derivative limits and reviewed scalar successor /
finite reflection are reused. No differentiated scalar forcing is used. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩
local notation "X" => EuclideanSpace ℝ (Fin (m+1))

theorem exists_actual_ambient_finite_order_normal_flux_scalar
    (k : ℕ) (P : X) (hP : P (Fin.last m)=0) (R : ℝ) (hR : 0<R)
    (Q : Fin (m+1) → WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (f : DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (hWeak : ∀ V : Wkp0SpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)),
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x∉ball P R → baseCoordCLM V x=0) →
      (∑ i,⟪wkpBaseCoordinateCLM (Q i),derivCoordCLM i V⟫_ℝ)=⟪f,baseCoordCLM V⟫_ℝ)
    (v f0 : X → ℝ) (hv : Continuous v) (hf0 : Continuous f0)
    (hBase : (wkpBaseCoordinateCLM (Q (Fin.last m)) : X → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1)∩ball P R)] v)
    (hF : (f : X → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1)∩ball P R)] f0)
    (H : Fin (m+1) → Fin (m+1) → X → ℝ)
    (hHC : ∀ j,j≠Fin.last m → ∀ i,Continuous (H j i))
    (hTangential : ∀ j,j≠Fin.last m → ∀ i,
      (wkpCoordinateCLM (singleDerivIndex (m+1) j) (Q i) : X → ℝ)
        =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1)∩ball P R)] H j i)
    (hG : ContDiff ℝ k (fun x : X =>
      (WithLp.toLp 2 (fun i => actualNormalFluxRecoveredGradient (Fin.last m) f0 H i x) : X)))
    (C a : ℝ≥0) (ha0 : 0<a) (ha1 : a<1)
    (hTop : HolderOnWith C a (iteratedFDeriv ℝ k (fun x : X =>
      (WithLp.toLp 2 (fun i => actualNormalFluxRecoveredGradient (Fin.last m) f0 H i x) : X)))
        (closedBall P R∩{x | 0≤x (Fin.last m)})) :
    ∃ (Z : X → ℝ) (A : ℝ≥0) (M : ℝ),
      ContDiff ℝ (k+1) Z ∧ HasCompactSupport Z ∧
      tsupport Z⊆ball P (R/8) ∧ HolderWith A a (iteratedFDeriv ℝ (k+1) Z) ∧
      EqOn Z v (closedBall P (R/32)∩{x | 0≤x (Fin.last m)}) ∧
      EqOn (gradient Z) (fun x : X =>
        (WithLp.toLp 2 (fun i => actualNormalFluxRecoveredGradient (Fin.last m) f0 H i x) : X))
          (closedBall P (R/32)∩{x | 0≤x (Fin.last m)}) ∧
      0≤M ∧ ∀ j≤k+1,∀ x,‖iteratedFDeriv ℝ j Z x‖≤M := by
  let G : X → X := fun x => WithLp.toLp 2
    (fun i => actualNormalFluxRecoveredGradient (Fin.last m) f0 H i x)
  let J : X → X →L[ℝ] ℝ := fun x => innerSL ℝ (G x)
  obtain ⟨hClassical,hDerivative⟩ :=
    actual_native_normal_flux_classical_of_tangential_rows
      (HalfSpace.isOpen_upper (m+1)) isOpen_ball Q f (Fin.last m) hWeak
        v f0 hv hf0 hBase hF H hHC hTangential
  have hJ : Continuous J := (innerSL ℝ).continuous.comp hG.continuous
  have hJet : ∀ x∈ball P R∩{x | 0≤x (Fin.last m)},
      HasFDerivWithinAt v (innerSL ℝ (G x)) {y | 0≤y (Fin.last m)} x := by
    apply actual_closed_halfspace_derivative_of_continuous_interior_jet v J P R
    · exact fun x hx => (hDerivative x ⟨hx.2,hx.1⟩).differentiableAt.differentiableWithinAt
    · exact hv.continuousOn
    · exact hJ.continuousOn
    · exact fun x hx => (hDerivative x ⟨hx.2,hx.1⟩).fderiv
  exact exists_actual_ambient_finite_successor_scalar_of_true_closed_gradient
    k P hP R hR v hv G hG C a ha0 ha1 hTop hJet

end WeightedCalderon.CriticalRegularity
