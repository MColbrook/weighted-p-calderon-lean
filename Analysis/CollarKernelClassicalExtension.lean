module
public import CollarKernelWordJets
public import CollarSmoothTensorData
public import PDE.Spaces.Sobolev.Extension.C1.ClassicalHigherOrder

/-! Actual finite-order ambient extensions of kernel columns, derived
from the proved coherent derivative fields. Interior classical derivatives
are identified with reverse-indexed true words; their uniform continuity
on the bounded domain follows from genuine continuous word fields on its
compact closure. Pinned finite-order geometric extension then constructs
an ambient representative. This justifies finite-order Gauss--Green use;
it does NOT assert one common ambient C-infinity bulk extension.
New proof assembly: Codex AI. PDEAtlas Team
Apache-2.0 finite-jet extension and actual Morrey geometry are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.SobolevLift
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology Distributions
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {m : ℕ} {Ω : Set (Space (m+1))}
variable [Boundary.C1ExtensionAtlas (m+1) Ω]
local instance : Fact (0 < m+1) := ⟨by omega⟩
local instance : Fact (1 ≤ ENNReal.ofReal (((2*(m+1) : ℕ) : ℝ))) := ⟨by
  apply ENNReal.one_le_ofReal.mpr
  exact_mod_cast (show 1 ≤ 2*(m+1) by omega)⟩
local notation "σ" => (((2*(m+1) : ℕ) : ℝ))
local notation "hmor" => WeightedCalderon.SuperquadraticSource.collarSource_dimension_lt_double (m+1) (by omega)
local notation "hconj" => WeightedCalderon.SuperquadraticSource.collarSource_double_holderConjugate (m+1) (by omega)
local notation "Y" => DerivLp (m+1) 2 Ω

 theorem coherentImageKernelWord_column_continuous
    (L : Y →L[ℝ] Y)
    (A : (j : ℕ) → (readoutRangeClosure L).toSubmodule →L[ℝ]
      W^{j+1,ENNReal.ofReal σ}(Ω))
    (α β : List (Fin (m+1))) (y : Space (m+1)) :
    Continuous (fun x => coherentImageKernelWord L A α β (x,y)) := by
  change Continuous (fun x => morreyOperatorWord hmor hconj A α x
    (readoutDenseMap L (closureEvaluationRiesz L (morreyOperatorWord hmor hconj A β) y)))
  exact (morreyOperatorWord_continuous hmor hconj A α).clm_apply continuous_const

 theorem coherentImageKernelWord_column_contDiffOn_closure
    (hΩ : IsOpen Ω) (L : Y →L[ℝ] Y)
    (A : (j : ℕ) → (readoutRangeClosure L).toSubmodule →L[ℝ]
      W^{j+1,ENNReal.ofReal σ}(Ω))
    (hA : ∀ j k z,baseRepresentative (A j z)
      =ᵐ[SobolevSpace.domainMeasure (m+1) Ω] baseRepresentative (A k z))
    (α β : List (Fin (m+1))) (y : Space (m+1)) :
    ContDiffOn ℝ ∞ (fun x => coherentImageKernelWord L A α β (x,y)) (closure Ω) := by
  change ContDiffOn ℝ ∞ (fun x => morreyOperatorWord hmor hconj A α x
    (readoutDenseMap L (closureEvaluationRiesz L (morreyOperatorWord hmor hconj A β) y))) (closure Ω)
  exact (morreyOperatorWord_contDiffOn_closure hΩ hmor hconj A hA α).clm_apply contDiffOn_const

 theorem coherentImageKernelWord_hasFDerivAt_left
    (hΩ : IsOpen Ω) (L : Y →L[ℝ] Y)
    (A : (j : ℕ) → (readoutRangeClosure L).toSubmodule →L[ℝ]
      W^{j+1,ENNReal.ofReal σ}(Ω))
    (hA : ∀ j k z,baseRepresentative (A j z)
      =ᵐ[SobolevSpace.domainMeasure (m+1) Ω] baseRepresentative (A k z))
    (α β : List (Fin (m+1))) (y : Space (m+1))
    {x : Space (m+1)} (hx : x ∈ Ω) :
    HasFDerivAt (fun t => coherentImageKernelWord L A α β (t,y))
      (coherentImageKernelWordDerivativeX L A α β (x,y)) x :=
  (coherentImageKernelWord_hasFDerivWithinAt_left hΩ L A hA α β y (subset_closure hx)).hasFDerivAt
    (mem_of_superset (hΩ.mem_nhds hx) subset_closure)

 theorem coherentImageKernelWord_iteratedPartial_eq_reverse
    (hΩ : IsOpen Ω) (L : Y →L[ℝ] Y)
    (A : (j : ℕ) → (readoutRangeClosure L).toSubmodule →L[ℝ]
      W^{j+1,ENNReal.ofReal σ}(Ω))
    (hA : ∀ j k z,baseRepresentative (A j z)
      =ᵐ[SobolevSpace.domainMeasure (m+1) Ω] baseRepresentative (A k z))
    (β α : List (Fin (m+1))) (y : Space (m+1)) :
    EqOn (PDE.iteratedPartialDeriv α (fun t => coherentImageKernelWord L A [] β (t,y)))
      (fun t => coherentImageKernelWord L A α.reverse β (t,y)) Ω := by
  induction α with
  | nil => exact fun x hx => rfl
  | cons i α ih =>
    intro x hx
    have heq : PDE.iteratedPartialDeriv α (fun t => coherentImageKernelWord L A [] β (t,y))
        =ᶠ[𝓝 x] fun t => coherentImageKernelWord L A α.reverse β (t,y) :=
      (show ∀ᶠ t in 𝓝 x,t ∈ Ω from hΩ.mem_nhds hx).mono (fun t ht => ih ht)
    change (fderiv ℝ (PDE.iteratedPartialDeriv α
      (fun t => coherentImageKernelWord L A [] β (t,y))) x) (EuclideanSpace.single i (1 : ℝ)) = _
    calc
      _ = (fderiv ℝ (fun t => coherentImageKernelWord L A α.reverse β (t,y)) x)
          (EuclideanSpace.single i (1 : ℝ)) := congrArg (fun T : Space (m+1) →L[ℝ] ℝ => T (EuclideanSpace.single i (1 : ℝ))) heq.fderiv_eq
      _ = coherentImageKernelWordDerivativeX L A α.reverse β (x,y) (EuclideanSpace.single i (1 : ℝ)) :=
        congrArg (fun T : Space (m+1) →L[ℝ] ℝ => T (EuclideanSpace.single i (1 : ℝ)))
          (coherentImageKernelWord_hasFDerivAt_left hΩ L A hA α.reverse β y hx).fderiv
      _ = _ := by
        rw [coherentImageKernelWordDerivativeX_axis]
        simp only [List.reverse_cons]

 theorem coherentImageKernelWord_column_contDiffUpToBoundary
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (L : Y →L[ℝ] Y)
    (A : (j : ℕ) → (readoutRangeClosure L).toSubmodule →L[ℝ]
      W^{j+1,ENNReal.ofReal σ}(Ω))
    (hA : ∀ j k z,baseRepresentative (A j z)
      =ᵐ[SobolevSpace.domainMeasure (m+1) Ω] baseRepresentative (A k z))
    (β : List (Fin (m+1))) (y : Space (m+1)) (k : ℕ) :
    ContDiffUpToBoundary k (fun x => coherentImageKernelWord L A [] β (x,y)) Ω := by
  refine ⟨((coherentImageKernelWord_column_contDiffOn_closure hΩ L A hA [] β y).of_le
    (by simp)).mono subset_closure,?_⟩
  intro α hα
  have hu := hΩb.isCompact_closure.uniformContinuousOn_of_continuous
    (coherentImageKernelWord_column_continuous L A α.reverse β y).continuousOn
  exact (hu.mono subset_closure).congr
    (fun x hx => (coherentImageKernelWord_iteratedPartial_eq_reverse hΩ L A hA β α y hx).symm)

section ActualDomain
variable (D : SmoothBoundedDomain (m+1))
local instance : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))) := D.geometricAtlas

 theorem actual_kernel_column_exists_finite_ambient_extension
    (L : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) →L[ℝ]
      DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (A : (j : ℕ) → (readoutRangeClosure L).toSubmodule →L[ℝ]
      W^{j+1,ENNReal.ofReal σ}((D.carrier : Set (Space (m+1)))))
    (hA : ∀ j k z,baseRepresentative (A j z)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] baseRepresentative (A k z))
    (β : List (Fin (m+1))) (y : Space (m+1)) (k : ℕ) :
    ∃ g : Space (m+1) → ℝ,ContDiff ℝ (k+1) g ∧ HasCompactSupport g ∧
      EqOn g (fun x => coherentImageKernelWord L A [] β (x,y))
        (closure (D.carrier : Set (Space (m+1)))) := by
  obtain ⟨g,hg,hgc,hgf⟩ :=
    (coherentImageKernelWord_column_contDiffUpToBoundary D.carrier.isOpen D.bounded
      L A hA β y (k+1)).exists_contDiff_succ_extension k D.carrier.isOpen D.bounded
        (WeightedCalderon.ConductivityMetric.source_domain_all_order_graph_boundary D (k+1))
  refine ⟨g,hg,hgc,?_⟩
  exact fun x hx => closure_minimal (fun t ht => hgf ht)
    (isClosed_eq hg.continuous (coherentImageKernelWord_column_continuous L A [] β y)) hx

end ActualDomain
end WeightedCalderon.GreenSource
