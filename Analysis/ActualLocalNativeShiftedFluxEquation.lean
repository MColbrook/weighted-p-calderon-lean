module

public import NativeShiftedFluxEquation
public import PDE.Elliptic.Regularity.Quasilinear.Interior.HigherOrder.Flux
public import PDE.Spaces.Sobolev.Calculus.Product.FirstOrder

/-!
# Actual native nonconstant Dirichlet-datum lifting for a Lipschitz C1 flux

A true H2 datum constructs the actual H1 nonlinear datum flux and its real
L2 divergence by the weak chain rule. Genuine H1/H10 integration by parts
identifies the source sign. The unknown remains only H1. Its genuine affine
trace condition constructs V=U-G in H10, and actual gradient identities give
the literal position-dependent centered flux J(DV+DG)-J(DG) with constructed
scalar L2 forcing f+div J(DG). No H2 of the unknown, datum-flux divergence
certificate, translated equation or forcing graph is assumed.
The separate ShiftedMonotoneFlux file by Codex AI supplies actual
coercivity and spatial-variation estimates, not used as equation premises here.
Reuse: PDEAtlas Team Apache-2.0 native weak chain and integration by parts;
Mathlib actual Lp/Hilbert pairing. New assembly: Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

theorem exists_actual_local_native_shifted_flux_equation {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (B : Set (EuclideanSpace ℝ (Fin n)))
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hJ : ContDiff ℝ 1 J)
    (C : ℝ≥0) (hLip : LipschitzWith C J)
    (G : WkpSpaceOn n 2 2 Ω) (U : WkpSpaceOn n 1 2 Ω)
    (htrace : U-lowerOrderCLM (by omega : 1 ≤ 2) G ∈ wkp0SubmoduleOn (n := n) (k := 1) (p := 2) (Ω := Ω))
    (f : DerivLp n 2 Ω)
    (hweak : ∀ w : Wkp0SpaceOn n 1 2 Ω,
      (∀ᵐ x ∂domainMeasure n Ω, x ∉ B → baseCoordCLM w x = 0) →
      Integrable (fun x => ⟪J (wkpGradientCLM U x),wkpGradientCLM (w : WkpSpaceOn n 1 2 Ω) x⟫_ℝ)
        (domainMeasure n Ω) ∧
      (∫ x,⟪J (wkpGradientCLM U x),wkpGradientCLM (w : WkpSpaceOn n 1 2 Ω) x⟫_ℝ ∂domainMeasure n Ω)=
        ∫ x,f x*wkpBaseCoordinateCLM (w : WkpSpaceOn n 1 2 Ω) x ∂domainMeasure n Ω) :
    ∃ (V : Wkp0SpaceOn n 1 2 Ω) (F : DerivLp n 2 Ω),
      (V : WkpSpaceOn n 1 2 Ω)=U-lowerOrderCLM (by omega : 1 ≤ 2) G ∧
      (F : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω]
        (fun x => f x+∑ i : Fin n,fderiv ℝ J (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) G) x)
          (wkpGradientCLM (partialDerivCLM i G) x) i) ∧
      ∀ w : Wkp0SpaceOn n 1 2 Ω,
      (∀ᵐ x ∂domainMeasure n Ω, x ∉ B → baseCoordCLM w x = 0) →
        Integrable (fun x => ⟪J (wkpGradientCLM (V : WkpSpaceOn n 1 2 Ω) x+
          wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) G) x)-
            J (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) G) x),
          wkpGradientCLM (w : WkpSpaceOn n 1 2 Ω) x⟫_ℝ) (domainMeasure n Ω) ∧
        (∫ x,⟪J (wkpGradientCLM (V : WkpSpaceOn n 1 2 Ω) x+
          wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) G) x)-
            J (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) G) x),
          wkpGradientCLM (w : WkpSpaceOn n 1 2 Ω) x⟫_ℝ ∂domainMeasure n Ω)=
            ∫ x,F x*wkpBaseCoordinateCLM (w : WkpSpaceOn n 1 2 Ω) x ∂domainMeasure n Ω := by
  obtain ⟨D,hD,hDEquation⟩ := exists_actual_native_H2_datum_flux_divergence hΩ hΩb J hJ C hLip G
  let V : Wkp0SpaceOn n 1 2 Ω := ⟨U-lowerOrderCLM (by omega : 1 ≤ 2) G,htrace⟩
  let F : DerivLp n 2 Ω := f+D
  have hGrad : wkpGradientCLM (V : WkpSpaceOn n 1 2 Ω)=
      wkpGradientCLM U-wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) G) := by
    change wkpGradientCLM (U-lowerOrderCLM (by omega : 1 ≤ 2) G)=_
    rw [map_sub]
  have hGradSum : ∀ᵐ x ∂domainMeasure n Ω,
      wkpGradientCLM (V : WkpSpaceOn n 1 2 Ω) x+
        wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) G) x=wkpGradientCLM U x := by
    rw [hGrad]
    filter_upwards [Lp.coeFn_sub (wkpGradientCLM U)
      (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) G))] with x hx
    rw [hx]
    simp only [Pi.sub_apply,sub_add_cancel]
  refine ⟨V,F,rfl,?_,?_⟩
  · filter_upwards [Lp.coeFn_add f D,hD] with x hx hDx
    change (f+D) x=_
    rw [hx,Pi.add_apply,hDx]
  · intro w hw
    obtain ⟨hiU,hU⟩ := hweak w hw
    obtain ⟨hiG,hG⟩ := hDEquation w
    have hPair : (fun x => ⟪J (wkpGradientCLM U x),wkpGradientCLM (w : WkpSpaceOn n 1 2 Ω) x⟫_ℝ-
        ⟪J (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) G) x),wkpGradientCLM (w : WkpSpaceOn n 1 2 Ω) x⟫_ℝ)
        =ᵐ[domainMeasure n Ω] fun x => ⟪J (wkpGradientCLM (V : WkpSpaceOn n 1 2 Ω) x+
          wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) G) x)-
            J (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) G) x),
          wkpGradientCLM (w : WkpSpaceOn n 1 2 Ω) x⟫_ℝ := by
      filter_upwards [hGradSum] with x hx
      rw [hx,inner_sub_left]
    refine ⟨(hiU.sub hiG).congr hPair,?_⟩
    rw [← integral_congr_ae hPair,integral_sub hiU hiG,hU,hG]
    rw [(real_L2_mul_integral f (wkpBaseCoordinateCLM (w : WkpSpaceOn n 1 2 Ω))).2,
      (real_L2_mul_integral F (wkpBaseCoordinateCLM (w : WkpSpaceOn n 1 2 Ω))).2]
    change ⟪f,baseCoordCLM w⟫_ℝ- -⟪D,baseCoordCLM w⟫_ℝ=⟪f+D,baseCoordCLM w⟫_ℝ
    rw [inner_add_left]
    ring


end WeightedCalderon.CriticalRegularity
