module
public import production_contract_full.SingularVariationStatements
public import FullPaperSingularH01AdmissibleBridge
public import PhysicalTraceCompatibility
/-! Exact finite-energy H1 lift and actual singular affine cost conversions.
No extension-admissibility certificate is added to the final theorem. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon MeasureTheory Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped ENNReal InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

theorem h1_finite_weighted_gradient_iff_native_admissible
    (D : SmoothBoundedDomain (m+1)) (hp : 1 < p) (hp2 : p < 2)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (ham : AEStronglyMeasurable a (domainMeasure D.carrier))
    (hγnonneg : ∀ᵐ x ∂domainMeasure D.carrier,0 ≤ γ x)
    (U : Hk (m+1) 1 (D.carrier : Set (Space (m+1)))) :
    HasFiniteWeightedGradient D.carrier p γ a (h1Gradient U) ↔
      SingularRecovery.IsAdmissible γ a
        (physicalLpOfL2 (toSourceDomain D) hp2 (wkpGradientCLM (toNativeHk U)))
        (0 : EllipticPdes.W1p0 (ENNReal.ofReal p) volume
          (D.carrier : Set (Space (m+1)))) := by
  let G : Lp (Space (m+1)) (ENNReal.ofReal p) (domainMeasure D.carrier) := physicalLpOfL2 (toSourceDomain D) hp2 (wkpGradientCLM (toNativeHk U))
  have hG : (G : Space (m+1) → Space (m+1)) =ᵐ[domainMeasure D.carrier]h1Gradient U :=
    (coeFn_physicalLpOfL2 (toSourceDomain D) hp2 (wkpGradientCLM (toNativeHk U))).trans
      (h1Gradient_eq_native_ae U).symm
  have hCrit :
      (∀ᵐ x ∂domainMeasure D.carrier,a x=0 → h1Gradient U x=0) ↔
      (∀ᵐ x ∂domainMeasure D.carrier,a x=0 → G x=0) := by
    constructor
    · intro hc
      filter_upwards [hc,hG] with x hx hg hax
      exact hg.trans (hx hax)
    · intro hc
      filter_upwards [hc,hG] with x hx hg hax
      exact hg.symm.trans (hx hax)
  have hQ :
      Integrable (fun x => ⟪h1Gradient U x,fluxDerivative p (γ x) (a x) (h1Gradient U x)⟫_ℝ)
        (domainMeasure D.carrier) ↔
      Integrable (fun x => ⟪G x,WeightedCalderon.fluxDerivative p (γ x) (a x) (G x)⟫_ℝ)
        (domainMeasure D.carrier) := by
    constructor <;> intro hi <;> apply hi.congr
    · filter_upwards [hG] with x hx
      rw [hx,fluxDerivative_eq_source]
    · filter_upwards [hG] with x hx
      rw [hx,fluxDerivative_eq_source]
  have hZero : DirichletGraph.vectorGradient
      (0 : EllipticPdes.W1p0 (ENNReal.ofReal p) volume (D.carrier : Set (Space (m+1))))=
      (0 : Lp (Space (m+1)) (ENNReal.ofReal p) (domainMeasure D.carrier)) := map_zero _
  change HasFiniteWeightedGradient D.carrier p γ a (h1Gradient U) ↔
    SingularRecovery.IsAdmissible γ a G
      (0 : EllipticPdes.W1p0 (ENNReal.ofReal p) volume (D.carrier : Set (Space (m+1))))
  simp only [SingularRecovery.IsAdmissible,hZero,add_zero]
  constructor
  · intro hf
    exact ⟨hCrit.mp hf.1,hQ.mp
      ((weighted_energy_integrable_iff_tensor (domainMeasure D.carrier) p hp γ a
        (h1Gradient U) hγm ham (h1_memW1p D.carrier U).gradient_memLp.aestronglyMeasurable
        hγnonneg hf.1).mp hf.2)⟩
  · rintro ⟨hc,he⟩
    have hc0 := hCrit.mpr hc
    exact ⟨hc0,(weighted_energy_integrable_iff_tensor (domainMeasure D.carrier) p hp γ a
      (h1Gradient U) hγm ham (h1_memW1p D.carrier U).gradient_memLp.aestronglyMeasurable
      hγnonneg hc0).mpr (hQ.mpr he)⟩

theorem singularAffineEnergy_eq_native_cost
    (D : SmoothBoundedDomain (m+1))
    (γ : Space (m+1) → ℝ) (a h : Space (m+1) → Space (m+1))
    (G : Lp (Space (m+1)) (ENNReal.ofReal p) (domainMeasure D.carrier))
    (hG : (G : Space (m+1) → Space (m+1)) =ᵐ[domainMeasure D.carrier]h)
    (W : H01 D.carrier) :
    singularAffineEnergy D.carrier p γ a h W=
      singularH10Cost (toSourceDomain D) γ a G (toNativeH01 W) := by
  apply integral_congr_ae
  filter_upwards [hG,h01Gradient_eq_native_ae W] with x hx hwx
  rw [hx,hwx]
  rfl

end PalomarPaper
end
