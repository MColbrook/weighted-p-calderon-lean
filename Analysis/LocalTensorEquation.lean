module

public import LinearizedTestEquation
public import PDE.Spaces.Sobolev.GraphSpace.Operators.Restriction

/-! Passing a literal tensor source equation from the physical domain
to an actual interior Sobolev observation window. Compact test values
and derivatives vanish outside the window, and the actual L2 restriction
has the original representative almost everywhere. No PDE bridge is
assumed. New bridge: Codex AI. -/

@[expose] public section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WeightedCalderon.LinearizedLocal

open MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Sobolev Topology

variable {n : ℕ}

 theorem integral_domain_eq_window (Ω V : Set (Space n)) (hV : MeasurableSet V)
    (hVΩ : V ⊆ Ω) (f : Space n → ℝ) (hz : ∀ x ∉ V, f x = 0) :
    (∫ x, f x ∂SobolevSpace.domainMeasure n Ω) =
      ∫ x, f x ∂SobolevSpace.domainMeasure n V := by
  calc
    _ = ∫ x in V, f x ∂SobolevSpace.domainMeasure n Ω :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm
    _ = _ := by
      rw [SobolevSpace.domainMeasure, Measure.restrict_restrict hV,
        inter_eq_left.mpr hVΩ]

 theorem tested_tensor_on_window
    (Ω : TopologicalSpace.Opens (Space n)) (V : Set (Space n)) (hV : IsOpen V)
    (hVΩ : V ⊆ (Ω : Set (Space n)))
    (p : ℝ) (γ : Space n → ℝ) (a : Space n → Space n)
    (F : DerivLp n 2 (Ω : Set (Space n))) (u : H¹(V))
    (htest : ∀ φ : SmoothTest Ω, tsupport (φ : Space n → ℝ) ⊆ V →
      (∫ x, ⟪fluxDerivative p (γ x) (a x) (wkpGradientCLM u x),
        gradient (φ : Space n → ℝ) x⟫_ℝ ∂domainMeasure Ω) =
        ∫ x, F x * φ x ∂domainMeasure Ω) :
    ∀ φ : TestFunctionOn n V,
      (∫ x, ⟪fluxDerivative p (γ x) (a x) (wkpGradientCLM u x),
        gradient φ.1.toFun x⟫_ℝ ∂SobolevSpace.domainMeasure n V) =
        ∫ x, restrictDerivLp hVΩ F x * φ.1.toFun x ∂SobolevSpace.domainMeasure n V := by
  intro φ
  let ψ : SmoothTest Ω := ⟨φ.1.toFun,φ.1.contDiff,φ.1.hasCompactSupport,φ.2.trans hVΩ⟩
  have heq := htest ψ φ.2
  have hz0 (x : Space n) (hx : x ∉ V) : φ.1.toFun x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hs => hx (φ.2 hs))
  have hzg (x : Space n) (hx : x ∉ V) : gradient φ.1.toFun x = 0 := by
    have hs : x ∉ tsupport φ.1.toFun := fun hs => hx (φ.2 hs)
    simp only [gradient, fderiv_of_notMem_tsupport ℝ hs, map_zero]
  have hl := integral_domain_eq_window (Ω : Set (Space n)) V hV.measurableSet hVΩ
    (fun x => ⟪fluxDerivative p (γ x) (a x) (wkpGradientCLM u x),gradient φ.1.toFun x⟫_ℝ)
    (fun x hx => by rw [hzg x hx,inner_zero_right])
  have hr := integral_domain_eq_window (Ω : Set (Space n)) V hV.measurableSet hVΩ
    (fun x => F x * φ.1.toFun x) (fun x hx => by rw [hz0 x hx,mul_zero])
  change (∫ x, ⟪fluxDerivative p (γ x) (a x) (wkpGradientCLM u x),
    gradient φ.1.toFun x⟫_ℝ ∂SobolevSpace.domainMeasure n (Ω : Set (Space n))) =
      ∫ x, F x * φ.1.toFun x ∂SobolevSpace.domainMeasure n (Ω : Set (Space n)) at heq
  rw [hl,hr] at heq
  refine heq.trans (integral_congr_ae ?_)
  filter_upwards [restrictDerivLp_apply_ae hVΩ F] with x hx
  rw [hx]

end WeightedCalderon.LinearizedLocal

end
