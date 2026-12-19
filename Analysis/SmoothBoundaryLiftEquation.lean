module
public import SmoothMatrixBoundaryLoad
public import WeightedBoundaryLiftPairing
public import NativeSmoothDatumShift

/-! True ambient boundary lifts and their actual weighted source loads.
The smooth lift may cross the boundary. Its native H1 graph is constructed,
its weak gradient is identified, and equality of the true DJ matrix with
the comparison conductivity ONLY on the compact lift support gives the
literal genuine compact-test equation. The actual weighted Hilbert lift
then has this very load pairing. No source/projection or DN conclusion is
assumed. New assembly: Codex AI; attributed actual
Sobolev uniqueness, compact IBP and tensor-pairing foundations reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology Distributions Gradient
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩

 def compactBoundaryLift (D : SmoothBoundedDomain (m+1))
    (φ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) : H¹((D.carrier : Set (Space (m+1)))) :=
  mkWkpSpaceOnOfContDiff (k := 1) (p := (2 : ENNReal)) (Ω := (D.carrier : Set (Space (m+1))))
    φ.toFun φ.contDiff φ.hasCompactSupport

 theorem compactBoundaryLift_base_ae (D : SmoothBoundedDomain (m+1))
    (φ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) :
    (wkpBaseCoordinateCLM (compactBoundaryLift D φ) : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] φ.toFun := by
  simpa only [compactBoundaryLift,wkpBaseCoordinateCLM_apply,baseIndex_toList,PDE.iteratedPartialDeriv] using
    mkWkpSpaceOnOfContDiff_apply_ae (k := 1) (p := (2 : ENNReal))
      (Ω := (D.carrier : Set (Space (m+1)))) φ.toFun φ.contDiff φ.hasCompactSupport (baseIndex (m+1) 1)

 theorem compactBoundaryLift_gradient_ae (D : SmoothBoundedDomain (m+1))
    (φ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) :
    (wkpGradientCLM (compactBoundaryLift D φ) : Space (m+1) → Space (m+1))
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] gradient φ.toFun :=
  wkpGradientCLM_ae_eq_gradient_of_contDiffOn D.carrier.isOpen (compactBoundaryLift D φ)
    ((φ.contDiff.of_le (by simp)).contDiffOn) (compactBoundaryLift_base_ae D φ)

 theorem matrixBoundaryForcingLp_supported (D : SmoothBoundedDomain (m+1))
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
    (φ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (V : Set (Space (m+1)))
    (hφ : tsupport φ.toFun ⊆ V) :
    ∀ᵐ x ∂domainMeasure D.carrier,x ∉ V →
      matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) G hG φ x=0 := by
  filter_upwards [matrixBoundaryForcingLp_ae (D.carrier : Set (Space (m+1))) G hG φ] with x hx hxV
  exact hx.trans (image_eq_zero_of_notMem_tsupport
    (fun hs => hxV (hφ (matrixBoundaryForcing_tsupport_subset G hG φ hs))))

 theorem matrixBoundaryLift_DJ_tested (D : SmoothBoundedDomain (m+1))
    (p : ℝ) (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
    (V : Set (Space (m+1)))
    (hGmatch : ∀ x ∈ (D.carrier : Set (Space (m+1))) ∩ V,∀ i j : Fin (m+1),
      G x i j=fluxDerivative p (γ x) (a x) (EuclideanSpace.single j (1 : ℝ)) i)
    (φ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hφ : tsupport φ.toFun ⊆ V)
    (ψ : SmoothTest D.carrier) :
    (∫ x,⟪fluxDerivative p (γ x) (a x) (gradient φ.toFun x),
      gradient (ψ : Space (m+1) → ℝ) x⟫_ℝ ∂domainMeasure D.carrier) =
      ∫ x,matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) G hG φ x*ψ x
        ∂domainMeasure D.carrier := by
  have heq : (fun x => ∑ i : Fin (m+1),matrixBoundaryFluxTest G hG φ i x*
      PDE.partialDeriv i (ψ : Space (m+1) → ℝ) x)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
        fun x => ⟪fluxDerivative p (γ x) (a x) (gradient φ.toFun x),
          gradient (ψ : Space (m+1) → ℝ) x⟫_ℝ := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    by_cases hs : x ∈ tsupport φ.toFun
    · calc
        _ = ∑ i : Fin (m+1),∑ j : Fin (m+1),G x i j*
            (gradient φ.toFun x) j*(gradient (ψ : Space (m+1) → ℝ) x) i := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [matrixBoundaryFluxTest_apply,Finset.sum_mul]
          simp only [PDE.gradient_apply_eq_partialDeriv]
        _ = ∑ i : Fin (m+1),∑ j : Fin (m+1),
            fluxDerivative p (γ x) (a x) (EuclideanSpace.single j (1 : ℝ)) i*
              (gradient φ.toFun x) j*(gradient (ψ : Space (m+1) → ℝ) x) i := by
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          rw [hGmatch x ⟨hx,hφ hs⟩ i j]
        _ = _ := WeightedCalderon.LinearizedLocal.matrix_bilinear _ _ _
    · have hgrad : gradient φ.toFun x=0 := by
        rw [gradient,fderiv_of_notMem_tsupport ℝ hs,map_zero]
      rw [hgrad,map_zero,inner_zero_left]
      apply Finset.sum_eq_zero
      intro i hi
      rw [image_eq_zero_of_notMem_tsupport
        (fun ht => hs (matrixBoundaryFluxTest_tsupport_subset G hG φ i ht)),zero_mul]
  exact (integral_congr_ae heq).symm.trans
    (matrixBoundaryForcing_tested (D.carrier : Set (Space (m+1))) G hG φ (atlasTestOfSmooth ψ))

end WeightedCalderon.GreenSource
namespace WeightedCalderon.SuperquadraticSource
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology Distributions Gradient
set_option autoImplicit false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

 theorem compactBoundaryLift_weighted_load_pairing
    (D : SmoothBoundedDomain (m+1)) (C N : ℝ) (hp : 2 < p) (hC : 0 ≤ C) (hN : 0 ≤ N)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (hγnonneg : ∀ᵐ x ∂domainMeasure D.carrier,0 ≤ γ x)
    (hγC : ∀ᵐ x ∂domainMeasure D.carrier,γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) (domainMeasure D.carrier))
    (haBound : ∀ᵐ x ∂domainMeasure D.carrier,‖a x‖≤N)
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
    (V : Set (Space (m+1)))
    (hGmatch : ∀ x ∈ (D.carrier : Set (Space (m+1))) ∩ V,∀ i j : Fin (m+1),
      G x i j=fluxDerivative p (γ x) (a x) (EuclideanSpace.single j (1 : ℝ)) i)
    (φ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hφ : tsupport φ.toFun ⊆ V)
    (ψ : SmoothTest D.carrier) :
    ⟪boundedH1WeightedGradient D C N hp hC hN γ a hγm hγnonneg hγC ha haBound (compactBoundaryLift D φ),
      (testEmbedding D C hp hC γ a hγm hγnonneg hγC ha ψ).val⟫_ℝ =
      ∫ x,matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) G hG φ x*ψ x
        ∂domainMeasure D.carrier := by
  calc
    _ = ∫ x,⟪fluxDerivative p (γ x) (a x) (wkpGradientCLM (compactBoundaryLift D φ) x),
        gradient (ψ : Space (m+1) → ℝ) x⟫_ℝ ∂domainMeasure D.carrier :=
      (boundedH1WeightedGradient_test_pairing D C N hp hC hN γ a hγm hγnonneg hγC ha haBound _ ψ).2
    _ = ∫ x,⟪fluxDerivative p (γ x) (a x) (gradient φ.toFun x),
        gradient (ψ : Space (m+1) → ℝ) x⟫_ℝ ∂domainMeasure D.carrier := by
      apply integral_congr_ae
      filter_upwards [compactBoundaryLift_gradient_ae D φ] with x hx
      rw [hx]
    _ = _ := matrixBoundaryLift_DJ_tested D p γ a G hG V hGmatch φ hφ ψ

end WeightedCalderon.SuperquadraticSource
