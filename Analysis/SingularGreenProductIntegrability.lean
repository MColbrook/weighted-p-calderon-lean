module

public import SingularGreenLocalIntegrability
public import PositiveKernelProducts

/-! True joint local Lebesgue L1 integrability across the diagonal of the
actual global constrained singular inverse. The smooth compact-source majorant gives
a uniform row-integral bound on every compact observation set. Tonelli and
actual product/restriction measure identities prove joint integrability;
no diagonal L2 row is assumed. Includes dimension two and every 1<p<2 with the displayed continuous fixed background and smooth regular set.
New proof: Codex AI. -/

@[expose] public section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
noncomputable section

namespace WeightedCalderon.SingularSource
open MeasureTheory Filter Set SobolevSpace.GraphSpace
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

 theorem actualSingularGreenKernel_integrable_compact_product
    (K L : Set (Space (m+1))) (hK : IsCompact K) (hL : IsCompact L)
    (hKΩ : K ⊆ R) (hLΩ : L ⊆ R) :
    Integrable Kern ((SobolevSpace.domainMeasure (m+1) K).prod (SobolevSpace.domainMeasure (m+1) L)) := by
  letI : IsFiniteMeasure (SobolevSpace.domainMeasure (m+1) K) := ⟨by
    change volume.restrict K univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top⟩
  letI : IsFiniteMeasure (SobolevSpace.domainMeasure (m+1) L) := ⟨by
    change volume.restrict L univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact hL.measure_lt_top⟩
  obtain ⟨g,hg,hrows⟩ := actualSingularGreenKernel_compact_column_bound D hp hp2 γ a hγ haCont R hR hRreg haR L hL hLΩ
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (hg.continuousOn.mono hKΩ)
  have hrowI : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) K,
      Integrable (fun y => Kern (x,y)) (SobolevSpace.domainMeasure (m+1) L) := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact (hrows x (hKΩ hx)).1
  have hrowB : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) K,
      (∫ y, Kern (x,y) ∂SobolevSpace.domainMeasure (m+1) L) ≤ |B|+1 := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    have hb : g x ≤ B := (le_abs_self (g x)).trans (by simpa only [Real.norm_eq_abs] using hB x hx)
    exact (hrows x (hKΩ hx)).2.trans (hb.trans ((le_abs_self B).trans (by linarith)))
  exact integrable_positive_kernel_of_row_bound
    (SobolevSpace.domainMeasure (m+1) K) (SobolevSpace.domainMeasure (m+1) L) Kern
    (actualSingularGreenKernel_measurable D hp hp2 γ a hγ haCont R hR hRreg haR)
    (actualSingularGreenKernel_nonnegative D hp hp2 γ a hγ haCont R hR hRreg haR)
    hrowI (|B|+1) hrowB

 theorem actualSingularGreenKernel_integrableOn_isCompact
    (K : Set (Space (m+1) × Space (m+1))) (hK : IsCompact K)
    (hKΩ : K ⊆ R ×ˢ R) :
    IntegrableOn Kern K (volume : Measure (Space (m+1) × Space (m+1))) := by
  let A := Prod.fst '' K
  let B := Prod.snd '' K
  have hA : IsCompact A := hK.image continuous_fst
  have hB : IsCompact B := hK.image continuous_snd
  have hAΩ : A ⊆ R := by
    rintro x ⟨q,hq,rfl⟩
    exact (hKΩ hq).1
  have hBΩ : B ⊆ R := by
    rintro y ⟨q,hq,rfl⟩
    exact (hKΩ hq).2
  have hI := actualSingularGreenKernel_integrable_compact_product D hp hp2 γ a hγ haCont R hR hRreg haR A B hA hB hAΩ hBΩ
  change Integrable Kern ((volume.restrict A).prod (volume.restrict B)) at hI
  rw [Measure.prod_restrict,← Measure.volume_eq_prod] at hI
  exact IntegrableOn.mono_set (show IntegrableOn Kern (A ×ˢ B) volume from hI)
    (fun q hq => ⟨⟨q,hq,rfl⟩,⟨q,hq,rfl⟩⟩)

 theorem actualSingularGreenKernel_integral_compact_product
    (K L : Set (Space (m+1))) (hK : IsCompact K) (hL : IsCompact L)
    (hKΩ : K ⊆ R) (hLΩ : L ⊆ R) :
    (∫ q, Kern q ∂(SobolevSpace.domainMeasure (m+1) K).prod (SobolevSpace.domainMeasure (m+1) L)) =
      ∫ x, ∫ y, Kern (x,y) ∂SobolevSpace.domainMeasure (m+1) L ∂SobolevSpace.domainMeasure (m+1) K :=
  integral_prod Kern (actualSingularGreenKernel_integrable_compact_product D hp hp2 γ a hγ haCont R hR hRreg haR K L hK hL hKΩ hLΩ)

end WeightedCalderon.SingularSource
end
