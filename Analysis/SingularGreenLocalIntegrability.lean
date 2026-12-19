module

public import SingularKernelSourceIdentity

/-! True column L1 integrability across poles of the actual global
singular constrained inverse, with one actual smooth compact-source
majorant before all poles for each compact source region. The genuine
singular maximum principle, actual source readings and Fatou supply the
bound; no uniform lower gradient band on R and no pole L2 assertion is
assumed. New proof: Codex AI. -/

@[expose] public section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
noncomputable section

namespace WeightedCalderon.SingularSource
open EllipticPdes MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open scoped InnerProductSpace ENNReal Sobolev Topology

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
variable (D : SmoothBoundedDomain (m+1)) (hp : 1 < p) (hp2 : p < 2)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (haCont : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (R : Set (Space (m+1))) (hR : IsOpen R)
    (hRreg : R ⊆ (D.carrier : Set (Space (m+1))) ∩ {y | a y ≠ 0})
    (haR : ContDiffOn ℝ (⊤ : ℕ∞) a R)
local notation "Kern" => actualSingularGreenKernel D hp hp2 γ a hγ haCont R hR hRreg haR

 theorem actualSingularGreenKernel_compact_column_bound
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ R) :
    ∃ g : Space (m+1) → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) g R ∧
      ∀ q ∈ R, Integrable (fun y => Kern (q,y)) (SobolevSpace.domainMeasure (m+1) K) ∧
        (∫ y, Kern (q,y) ∂SobolevSpace.domainMeasure (m+1) K) ≤ g q := by
  obtain ⟨χ,V,hχ,hχc,hχR,hV,hKV,hVR,hχone,hχrange⟩ :=
    WeightedCalderon.Extension.exists_cutoff_one_near_compact K R hK hR hKR
  let χt : SmoothTest (⟨R,hR⟩ : TopologicalSpace.Opens (Space (m+1))) := ⟨χ,hχ,hχc,hχR⟩
  have hweight := actualSingularGreenKernel_weighted_integrable D hp hp2 γ a hγ haCont R hR hRreg haR χt
    (fun y => (hχrange y).1)
  refine ⟨actualSingularSmoothReading D hp hp2 γ a hγ haCont R hR hRreg haR χt,hweight.1,fun q hq => ?_⟩
  obtain ⟨hi,hb⟩ := hweight.2 q hq
  have hKΩ : K ⊆ (D.carrier : Set (Space (m+1))) := hKR.trans (hRreg.trans inter_subset_left)
  have hμ : (domainMeasure D.carrier).restrict K = SobolevSpace.domainMeasure (m+1) K := by
    rw [domainMeasure,Measure.restrict_restrict hK.measurableSet,inter_eq_left.mpr hKΩ]
  have hiK : Integrable (fun y => Kern (q,y) * χ y) (SobolevSpace.domainMeasure (m+1) K) := by
    have h := hi.integrableOn (s := K)
    change Integrable (fun y => Kern (q,y) * χ y) ((domainMeasure D.carrier).restrict K) at h
    rw [hμ] at h
    exact h
  have heq : (fun y => Kern (q,y) * χ y) =ᵐ[SobolevSpace.domainMeasure (m+1) K] fun y => Kern (q,y) := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
    rw [hχone (hKV hy),mul_one]
  refine ⟨hiK.congr heq,?_⟩
  calc
    _ = ∫ y, Kern (q,y) * χ y ∂SobolevSpace.domainMeasure (m+1) K := (integral_congr_ae heq).symm
    _ ≤ ∫ y, Kern (q,y) * χ y ∂domainMeasure D.carrier := by
      rw [← hμ]
      apply setIntegral_le_integral hi
      exact Eventually.of_forall fun y => mul_nonneg
        (actualSingularGreenKernel_nonnegative D hp hp2 γ a hγ haCont R hR hRreg haR (q,y))
        (hχrange y).1
    _ ≤ _ := hb

 theorem actualSingularGreenKernel_integrable_on_compact
    (q : Space (m+1)) (hq : q ∈ R)
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ R) :
    Integrable (fun y => Kern (q,y)) (SobolevSpace.domainMeasure (m+1) K) := by
  obtain ⟨g,hg,hbound⟩ := actualSingularGreenKernel_compact_column_bound D hp hp2 γ a hγ haCont R hR hRreg haR K hK hKR
  exact (hbound q hq).1

end WeightedCalderon.SingularSource
end
