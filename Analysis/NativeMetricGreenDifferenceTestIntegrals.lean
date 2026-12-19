module
public import NativeMetricGreenDifferenceRepresentation
public import NativeDistributionReadingUniqueness
/-! Actual compact integration and weighted smooth-test separation.
All convergence and same-distribution readings are proved using the true
compact support and native test definitions. Codex AI,
reusing attributed Mathlib and native distribution uniqueness. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace CalderonN
open scoped ENNReal ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem nativeMetricGreenDifference_compact_mul_integrable
    (O : Opens E) (a : E → ℝ) (ha : ContDiffOn ℝ ∞ a (O : Set E))
    (f : 𝓓(O,ℝ)) : Integrable (fun x => a x*f x) := by
  have hc : ContDiff ℝ ∞ (fun x => f x*a x) :=
    CalderonN.Elliptic.contDiff_mul_of_tsupport_subset O.isOpen f.contDiff f.tsupport_subset ha
  have hK : HasCompactSupport (fun x => f x*a x) :=
    f.hasCompactSupport.mono (fun x hx hz => hx (by
      change f x*a x = 0
      rw [hz,zero_mul]))
  apply (hc.continuous.integrable_of_hasCompactSupport hK).congr
  exact Filter.Eventually.of_forall (fun x => mul_comm _ _)

theorem nativeMetricGreenDifference_weighted_test_separation
    (O : Opens E) (ρ F : E → ℝ)
    (hρ : ContDiffOn ℝ ∞ ρ (O : Set E))
    (hρne : ∀ x ∈ (O : Set E),ρ x ≠ 0)
    (hF : ContDiffOn ℝ ∞ F (O : Set E))
    (hTest : ∀ φ : 𝓓(O,ℝ), (∫ x,φ x*(ρ x*F x)) = 0) :
    EqOn F (fun _ => 0) (O : Set E) := by
  have hLI : LocallyIntegrableOn (fun x => ρ x*F x) (O : Set E)
      (volume.restrict (O : Set E)) :=
    (hρ.mul hF).continuousOn.locallyIntegrableOn O.isOpen.measurableSet
  have hLI0 : LocallyIntegrableOn (fun x => ρ x*(0 : ℝ)) (O : Set E)
      (volume.restrict (O : Set E)) :=
    (hρ.mul contDiffOn_const).continuousOn.locallyIntegrableOn O.isOpen.measurableSet
  have hRead : (0 : 𝓓'(O,ℝ)).comp (TestFunction.monoCLM ℝ :
      𝓓(O,ℝ) →L[ℝ] 𝓓(O,ℝ)) =
      Distribution.ofFun O (fun x => ρ x*F x) (volume.restrict (O : Set E)) ⊤ := by
    ext φ
    change 0 = Distribution.ofFun O (fun x => ρ x*F x) (volume.restrict (O : Set E)) ⊤ φ
    rw [Distribution.ofFun_apply hLI]
    change 0 = ∫ x in (O : Set E),φ x*(ρ x*F x)
    have hset : (∫ x in (O : Set E),φ x*(ρ x*F x)) = ∫ x,φ x*(ρ x*F x) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        have hz : φ x = 0 := image_eq_zero_of_notMem_tsupport
          (fun ht => hx (φ.tsupport_subset ht))
        rw [hz,zero_mul])
    exact (hset.trans (hTest φ)).symm
  have hRead0 : (0 : 𝓓'(O,ℝ)).comp (TestFunction.monoCLM ℝ :
      𝓓(O,ℝ) →L[ℝ] 𝓓(O,ℝ)) =
      Distribution.ofFun O (fun x => ρ x*(0 : ℝ)) (volume.restrict (O : Set E)) ⊤ := by
    ext φ
    change 0 = Distribution.ofFun O (fun x => ρ x*(0 : ℝ)) (volume.restrict (O : Set E)) ⊤ φ
    rw [Distribution.ofFun_apply hLI0]
    simp
  have heq := native_distribution_density_readings_agree O O O (le_refl O) (le_refl O)
    ρ hρ hρne (0 : 𝓓'(O,ℝ)) F (fun _ => 0) hF contDiffOn_const hRead hRead0
  intro x hx
  exact heq ⟨hx,hx⟩

end WeightedCalderon.DistributionRegularity
end
