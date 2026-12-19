module

public import SingularSmoothSourceReadings

/-! True integrated reciprocity of the actual smooth source readings of
the global constrained singular inverse. It follows from the actual L2
self-adjoint source operator, the proved source representatives and the
actual compact support of both regular tests. Arbitrary reading values
outside the open regular region do not enter either integral.
New proof: Codex AI. No kernel/Fubini or inverse
symmetry certificate is assumed. Dimension two is retained. -/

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
local notation "S0" => actualSingularSourceH1 D hp hp2 γ a hγ haCont
local notation "rsource" => regularTestSource D.carrier (⟨R,hR⟩ : TopologicalSpace.Opens (Space (m+1)))
  D.bounded (hRreg.trans inter_subset_left)
local notation "reading" => actualSingularSmoothReading D hp hp2 γ a hγ haCont R hR hRreg haR

 theorem actualSingularSmoothReading_pairing_eq_inner
    (φ ψ : SmoothTest (⟨R,hR⟩ : TopologicalSpace.Opens (Space (m+1)))) :
    Integrable (fun x => reading φ x * ψ x) (domainMeasure D.carrier) ∧
    (∫ x, reading φ x * ψ x ∂domainMeasure D.carrier) =
      ⟪wkpBaseCoordinateCLM (S0 (rsource φ)),rsource ψ⟫_ℝ := by
  have hI : Integrable (fun x => reading φ x * ψ x) :=
    Nonlinear.integrable_compact_test_mul_of_continuousOn R (reading φ) ψ
      (actualSingularSmoothReading_smooth D hp hp2 γ a hγ haCont R hR hRreg haR φ).continuousOn
      ψ.continuous ψ.hasCompactSupport ψ.tsupport_subset
  refine ⟨hI.restrict,?_⟩
  have hRΩ : R ⊆ (D.carrier : Set (Space (m+1))) := hRreg.trans inter_subset_left
  have hr : reading φ =ᵐ[(domainMeasure D.carrier).restrict R]
      (wkpBaseCoordinateCLM (S0 (rsource φ)) : Space (m+1) → ℝ) := by
    simpa only [domainMeasure,SobolevSpace.domainMeasure,Measure.restrict_restrict hR.measurableSet,
      inter_eq_left.mpr hRΩ] using
      actualSingularSmoothReading_ae D hp hp2 γ a hγ haCont R hR hRreg haR φ
  have hcond := (ae_restrict_iff' hR.measurableSet).mp hr
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hcond,regularTestSource_ae D.carrier ⟨R,hR⟩ D.bounded hRΩ ψ] with x hx hψ
  by_cases hxR : x ∈ R
  · rw [hx hxR,hψ]
    simp only [Real.inner_apply,mul_comm]
  · have hz : ψ x = 0 := image_eq_zero_of_notMem_tsupport (fun hs => hxR (ψ.tsupport_subset hs))
    rw [hψ,hz]
    simp

 theorem actualSingularSmoothReading_integral_reciprocity
    (φ ψ : SmoothTest (⟨R,hR⟩ : TopologicalSpace.Opens (Space (m+1)))) :
    Integrable (fun x => reading φ x * ψ x) (domainMeasure D.carrier) ∧
    Integrable (fun x => φ x * reading ψ x) (domainMeasure D.carrier) ∧
    (∫ x, reading φ x * ψ x ∂domainMeasure D.carrier) =
      ∫ x, φ x * reading ψ x ∂domainMeasure D.carrier := by
  have h1 := actualSingularSmoothReading_pairing_eq_inner D hp hp2 γ a hγ haCont R hR hRreg haR φ ψ
  have h2 := actualSingularSmoothReading_pairing_eq_inner D hp hp2 γ a hγ haCont R hR hRreg haR ψ φ
  have hswap : (fun x => reading ψ x * φ x) = fun x => φ x * reading ψ x :=
    funext fun _ => mul_comm _ _
  refine ⟨h1.1,by simpa only [hswap] using h2.1,?_⟩
  calc
    _ = ⟪wkpBaseCoordinateCLM (S0 (rsource φ)),rsource ψ⟫_ℝ := h1.2
    _ = ⟪rsource φ,wkpBaseCoordinateCLM (S0 (rsource ψ))⟫_ℝ :=
      actualSingularSource_value_symmetry D hp hp2 γ a hγ haCont (rsource φ) (rsource ψ)
    _ = ⟪wkpBaseCoordinateCLM (S0 (rsource ψ)),rsource φ⟫_ℝ := real_inner_comm _ _
    _ = ∫ x, reading ψ x * φ x ∂domainMeasure D.carrier := h2.2.symm
    _ = _ := by rw [hswap]

end WeightedCalderon.SingularSource
end
