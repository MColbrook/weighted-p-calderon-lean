module
public import FullHolderTopJetNormEquivalence
public import FullHolderClassicalScalarNormEquivalence
public import FullHolderSmoothScalarJet
public import FullHolderActualSpatialDivergenceReading
public import FullHolderOpenDomainLocality
public import OriginalNoncriticalSmoothTensorSource
public import SourceBoundaryC2Holder
public import LocalWeakFlux
/-! Original-domain full Holder model primitives. The closure selector acts
as the identity on the true domain; its off-domain values are immaterial.
The source smooth atlas is the already constructed genuine smooth atlas.
The background record contains only explicit actual scalar / derivative /
weak-equation conclusions and is CONSTRUCTED from original weak data in a
separate theorem; it is never a final caller certificate. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set Filter MeasureTheory
open WeightedCalderon.WeakProblem
open scoped Topology ContDiff Gradient ENNReal
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "E" => Space (m+1)

def originalHolderClosureRetraction (D : SmoothBoundedDomain (m+1)) :
    E → closure (D.carrier : Set E) := by
  classical
  exact fun x =>
    if hx : x∈closure (D.carrier : Set E) then ⟨x,hx⟩
    else ⟨D.nonempty.some,subset_closure D.nonempty.some_mem⟩

theorem originalHolderClosureRetraction_coe
    (D : SmoothBoundedDomain (m+1)) {x : E} (hx : x∈D.carrier) :
    (originalHolderClosureRetraction D x : E)=x := by
  classical
  simp [originalHolderClosureRetraction,subset_closure hx]

instance originalHolderClosureNonempty (D : SmoothBoundedDomain (m+1)) :
    Nonempty (closure (D.carrier : Set E)) :=
  ⟨originalHolderClosureRetraction D 0⟩

abbrev OriginalHolderScalar (D : SmoothBoundedDomain (m+1)) (a : ℝ) :=
  HolderScalar (closure (D.carrier : Set E)) a

abbrev OriginalHolder1 (D : SmoothBoundedDomain (m+1)) (a : ℝ) :=
  FullHolder1 (closure (D.carrier : Set E)) (m+1) (originalHolderClosureRetraction D)
    (D.carrier : Set E) D.carrier.isOpen a

abbrev OriginalHolder2 (D : SmoothBoundedDomain (m+1)) (a : ℝ) :=
  FullHolder2 (closure (D.carrier : Set E)) (m+1) (originalHolderClosureRetraction D)
    (D.carrier : Set E) D.carrier.isOpen a

abbrev OriginalHolderZero (D : SmoothBoundedDomain (m+1)) (a : ℝ) :=
  fullHolder2ZeroBoundary (closure (D.carrier : Set E)) (m+1)
    (originalHolderClosureRetraction D) (D.carrier : Set E) D.carrier.isOpen a
      {x | (x : E)∈frontier (D.carrier : Set E)}

def originalHolderNonlinearMap (D : SmoothBoundedDomain (m+1)) (a p : ℝ)
    (f0 : OriginalHolder2 D a) (inv0 pow0 pow1 : OriginalHolderScalar D a) :
    (OriginalHolder1 D a × OriginalHolderZero D a) → OriginalHolderScalar D a :=
  holderNonlinearDirichletMap (closure (D.carrier : Set E)) (m+1)
    (originalHolderClosureRetraction D) (D.carrier : Set E) D.carrier.isOpen a
      {x | (x : E)∈frontier (D.carrier : Set E)} p f0 inv0 pow0 pow1

structure OriginalHolderNonlinearBackground
    (D : SmoothBoundedDomain (m+1)) (a p : ℝ)
    (gamma fBoundary u : E → ℝ) (g : E → E) where
  psi : E → ℝ
  smooth : ContDiff ℝ ∞ psi
  compact : HasCompactSupport psi
  boundary : EqOn psi fBoundary (frontier (D.carrier : Set E))
  actual_gradient : EqOn (gradient psi) g (closure (D.carrier : Set E))
  value_ae : psi=ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier] u
  gradient_ae : gradient psi=ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier] g
  original_weak : IsWeakSolution D.carrier p gamma psi (gradient psi)
  original_trace : SameTrace D.carrier p psi fBoundary (gradient psi) (gradient fBoundary)
  scalar : OriginalHolder2 D a
  scalar_value : ∀ x : closure (D.carrier : Set E),
    holderScalarValue _ scalar.val.1 x=psi x
  scalar_gradient : ∀ (i : Fin (m+1)) (x : closure (D.carrier : Set E)),
    holderScalarValue _ (scalar.val.2.1 i) x=gradient psi x i
  scalar_hessian : ∀ (i j : Fin (m+1)) (x : closure (D.carrier : Set E)),
    holderScalarValue _ (scalar.val.2.2 i j) x=
      PDE.partialDeriv j (PDE.partialDeriv i psi) x
  coefficient : OriginalHolder1 D a
  coefficient_value : ∀ x : closure (D.carrier : Set E),
    holderScalarValue _ coefficient.val.1 x=gamma x
  coefficient_gradient : ∀ (i : Fin (m+1)) (x : closure (D.carrier : Set E)),
    holderScalarValue _ (coefficient.val.2 i) x=PDE.partialDeriv i gamma x
  reciprocal : OriginalHolderScalar D a
  power0 : OriginalHolderScalar D a
  power1 : OriginalHolderScalar D a
  positive : ∀ x : closure (D.carrier : Set E),
    0<∑ i : Fin (m+1),(holderScalarValue _ (scalar.val.2.1 i) x)^2
  reciprocal_value : ∀ x : closure (D.carrier : Set E),
    holderScalarValue _ reciprocal x=
      (∑ i : Fin (m+1),(holderScalarValue _ (scalar.val.2.1 i) x)^2)⁻¹
  power0_value : ∀ x : closure (D.carrier : Set E),
    holderScalarValue _ power0 x=
      (∑ i : Fin (m+1),(holderScalarValue _ (scalar.val.2.1 i) x)^2)^((p-2)/2)
  power1_value : ∀ x : closure (D.carrier : Set E),
    holderScalarValue _ power1 x=
      (∑ i : Fin (m+1),(holderScalarValue _ (scalar.val.2.1 i) x)^2)^((p-2)/2-1)
  residual_zero : originalHolderNonlinearMap D a p scalar reciprocal power0 power1
    (coefficient,0)=0

theorem originalHolderBackground_nonlinear_smooth
    (D : SmoothBoundedDomain (m+1)) (a p : ℝ)
    (gamma fBoundary u : E → ℝ) (g : E → E)
    (B : OriginalHolderNonlinearBackground D a p gamma fBoundary u g) :
    ContDiffAt ℝ ⊤
      (originalHolderNonlinearMap D a p B.scalar B.reciprocal B.power0 B.power1)
      (B.coefficient,0) :=
  holderNonlinearDirichletMap_contDiffAt_background
    (closure (D.carrier : Set E)) (m+1) (originalHolderClosureRetraction D)
    (D.carrier : Set E) D.carrier.isOpen a
    {x | (x : E)∈frontier (D.carrier : Set E)} p
    B.scalar B.reciprocal B.power0 B.power1 B.coefficient

end WeightedCalderon.HolderBanach
end
