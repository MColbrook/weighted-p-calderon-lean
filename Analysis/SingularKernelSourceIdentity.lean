module

public import SingularSmoothSourceReadings
public import PositiveColumnIntegrability

/-! True off-pole compact source representation and column Fatou bound
for the actual positive global singular inverse. The source point map,
positivity, actual regular-window kernel and smooth readings have all
been constructed; no desired kernel/source identity is assumed. The
majorant is one actual smooth inverse reading before all poles.
New proof: Codex AI. -/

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
local notation "Kern" => actualSingularGreenKernel D hp hp2 γ a hγ haCont R hR hRreg haR
local notation "reading" => actualSingularSmoothReading D hp hp2 γ a hγ haCont R hR hRreg haR
local notation "point" => actualSingularSourcePointValue D hp hp2 γ a hγ haCont R hR hRreg haR
local notation "rsource" => regularTestSource D.carrier (⟨R,hR⟩ : TopologicalSpace.Opens (Space (m+1)))
  D.bounded (hRreg.trans inter_subset_left)

 theorem actualSingularGreenKernel_off_pole_source
    (q : Space (m+1)) (hq : q ∈ R)
    (φ : SmoothTest (⟨R,hR⟩ : TopologicalSpace.Opens (Space (m+1))))
    (hqφ : q ∉ tsupport (φ : Space (m+1) → ℝ)) :
    Integrable (fun y => Kern (q,y) * φ y) (domainMeasure D.carrier) ∧
      (∫ y, Kern (q,y) * φ y ∂domainMeasure D.carrier) = point q hq φ := by
  let F := rsource φ
  have hF : ∀ᵐ y ∂domainMeasure D.carrier, y ∉ tsupport (φ : Space (m+1) → ℝ) → F y = 0 := by
    filter_upwards [regularTestSource_ae D.carrier ⟨R,hR⟩ D.bounded (hRreg.trans inter_subset_left) φ] with y hy hout
    exact hy.trans (image_eq_zero_of_notMem_tsupport hout)
  obtain ⟨V,hV,hVΩ,hqV,f,hf,hfrep,hi,he⟩ := actualSingularGreenKernel_compact_source D hp hp2 γ a hγ haCont
    R hR hRreg haR (tsupport (φ : Space (m+1) → ℝ)) φ.hasCompactSupport φ.tsupport_subset F hF q hq hqφ
  have hread := actualSingularSmoothReading_ae D hp hp2 γ a hγ haCont R hR hRreg haR φ
  have hfg : f =ᵐ[SobolevSpace.domainMeasure (m+1) (V ∩ R)] reading φ := by
    filter_upwards [ae_mono (domainMeasure_le inter_subset_left) hfrep,
      ae_mono (domainMeasure_le inter_subset_left) (restrictDerivLp_apply_ae hVΩ (wkpBaseCoordinateCLM (S0 F))),
      ae_mono (domainMeasure_le inter_subset_right) hread] with y hfy hry hφy
    change f y = restrictDerivLp hVΩ (wkpBaseCoordinateCLM (S0 F)) y at hfy
    rw [hry] at hfy
    exact hfy.trans hφy.symm
  have hsame := Measure.eqOn_open_of_ae_eq hfg (hV.inter hR) (hf.continuousOn.mono inter_subset_left)
    ((actualSingularSmoothReading_smooth D hp hp2 γ a hγ haCont R hR hRreg haR φ).continuousOn.mono inter_subset_right)
    ⟨hqV,hq⟩
  have hprod : (fun y => Kern (q,y) * F y) =ᵐ[domainMeasure D.carrier] fun y => Kern (q,y) * φ y :=
    (regularTestSource_ae D.carrier ⟨R,hR⟩ D.bounded (hRreg.trans inter_subset_left) φ).mono
      (fun y hy => congrArg (fun t => Kern (q,y)*t) hy)
  exact ⟨hi.congr hprod,((integral_congr_ae hprod).symm.trans he).trans hsame⟩

 theorem actualSingularGreenKernel_weighted_integrable
    (χ : SmoothTest (⟨R,hR⟩ : TopologicalSpace.Opens (Space (m+1)))) (hχ : ∀ y, 0 ≤ χ y) :
    ContDiffOn ℝ (⊤ : ℕ∞) (reading χ) R ∧
      ∀ q ∈ R, Integrable (fun y => Kern (q,y) * χ y) (domainMeasure D.carrier) ∧
        (∫ y, Kern (q,y) * χ y ∂domainMeasure D.carrier) ≤ reading χ q := by
  refine ⟨actualSingularSmoothReading_smooth D hp hp2 γ a hγ haCont R hR hRreg haR χ,?_⟩
  intro q hq
  exact positive_column_integrable_mul_test (⟨R,hR⟩ : TopologicalSpace.Opens (Space (m+1)))
    (domainMeasure D.carrier) q hq (fun y => Kern (q,y))
    ((actualSingularGreenKernel_measurable D hp hp2 γ a hγ haCont R hR hRreg haR).comp
      (measurable_const.prodMk measurable_id))
    (fun y => actualSingularGreenKernel_nonnegative D hp hp2 γ a hγ haCont R hR hRreg haR (q,y))
    (actualSingularGreenKernel_diagonal D hp hp2 γ a hγ haCont R hR hRreg haR q)
    (point q hq) (actualSingularSourcePointValue_nonnegative D hp hp2 γ a hγ haCont R hR hRreg haR q hq)
    (actualSingularGreenKernel_off_pole_source D hp hp2 γ a hγ haCont R hR hRreg haR q hq) χ hχ

end WeightedCalderon.SingularSource
end
