module

public import CompactOscillation
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Actual smooth compact double-kernel oscillatory pairings decay rapidly

This includes genuine integrability, Fubini, and the volume-preserving
WithLp product equivalence. The phase is exactly the difference of the
two linear boundary-wave phases. No decay or kernel-integrability premise
is assumed; both follow from actual smooth compact support. Constructing
the physical critical-weight smoothing kernel remains a separate obligation.
Author: Codex AI. Reuses Mathlib measure transport,
Fubini and the attributed Schwartz Fourier decay proof.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.BoundaryRapid

open MeasureTheory
open scoped ContDiff InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

set_option backward.isDefEq.respectTransparency false

def pairedKernelIntegrand (K : E × E → ℂ) (ξ : E) (h : ℝ) (q : E × E) : ℂ :=
  Complex.exp (((-((⟪q.1,ξ⟫_ℝ - ⟪q.2,ξ⟫_ℝ) / h) : ℝ) : ℂ) * Complex.I) * K q

def pairedKernelIntegral (K : E × E → ℂ) (ξ : E) (h : ℝ) : ℂ :=
  ∫ x, ∫ y, pairedKernelIntegrand K ξ h (x,y)

theorem pairedKernelIntegrand_integrable (K : E × E → ℂ) (hK : ContDiff ℝ ∞ K)
    (hc : HasCompactSupport K) (ξ : E) (h : ℝ) :
    Integrable (pairedKernelIntegrand K ξ h) (volume.prod volume) := by
  have hphase : Continuous (fun q : E × E ↦
      Complex.exp (((-((⟪q.1,ξ⟫_ℝ - ⟪q.2,ξ⟫_ℝ) / h) : ℝ) : ℂ) * Complex.I)) := by
    fun_prop
  have hcont : Continuous (pairedKernelIntegrand K ξ h) := hphase.mul hK.continuous
  have hcomp : HasCompactSupport (pairedKernelIntegrand K ξ h) := hc.mul_left
  exact hcont.integrable_of_hasCompactSupport hcomp

theorem pairedKernelIntegral_eq_compactOscillatoryIntegral
    (K : E × E → ℂ) (hK : ContDiff ℝ ∞ K) (hc : HasCompactSupport K) (ξ : E) (h : ℝ) :
    pairedKernelIntegral K ξ h =
      compactOscillatoryIntegral (fun q : WithLp 2 (E × E) ↦ K (WithLp.ofLp q))
        (WithLp.toLp 2 (ξ,-ξ)) h := by
  let H := pairedKernelIntegrand K ξ h
  have hI : Integrable H (volume.prod volume) := pairedKernelIntegrand_integrable K hK hc ξ h
  have hEmb : MeasurableEmbedding (@WithLp.ofLp 2 (E × E)) :=
    (MeasurableEquiv.toLp 2 (E × E)).symm.measurableEmbedding
  calc
    _ = ∫ q : E × E, H q := (integral_prod H hI).symm
    _ = ∫ q : WithLp 2 (E × E), H (WithLp.ofLp q) :=
      ((WithLp.volume_preserving_ofLp E E).integral_comp hEmb H).symm
    _ = _ := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro q
      simp only [H, pairedKernelIntegrand, compactOscillatoryIntegral,
        WithLp.prod_inner_apply, WithLp.ofLp_toLp, inner_neg_right, sub_eq_add_neg]

theorem smooth_compact_double_oscillatory_rapid (K : E × E → ℂ)
    (hK : ContDiff ℝ ∞ K) (hc : HasCompactSupport K) (ξ : E) (hξ : ξ ≠ 0) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → ‖pairedKernelIntegral K ξ h‖ ≤ C * h ^ N := by
  let F : WithLp 2 (E × E) → ℂ := fun q ↦ K (WithLp.ofLp q)
  have hF : ContDiff ℝ ∞ F := hK.comp WithLp.contDiff_ofLp
  have hFc : HasCompactSupport F :=
    hc.comp_homeomorph (WithLp.prodContinuousLinearEquiv 2 ℝ E E).toHomeomorph
  have hfreq : (WithLp.toLp 2 (ξ,-ξ) : WithLp 2 (E × E)) ≠ 0 := by
    intro hz
    have he := congrArg (fun q : WithLp 2 (E × E) ↦ (WithLp.ofLp q).1) hz
    exact hξ he
  obtain ⟨C,hC,hbound⟩ := smooth_compact_oscillatory_rapid F hF hFc (WithLp.toLp 2 (ξ,-ξ)) hfreq N
  refine ⟨C,hC,fun h hh ↦ ?_⟩
  rw [pairedKernelIntegral_eq_compactOscillatoryIntegral K hK hc ξ h]
  exact hbound h hh

end WeightedCalderon.BoundaryRapid
