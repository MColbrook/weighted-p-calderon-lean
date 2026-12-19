module

public import NativeShiftedFluxEquation
public import NativeFirstFieldGradientIdentity
public import PDE.Spaces.Sobolev.GraphSpace.Operators.BaseInjectivity
public import PDE.Spaces.Sobolev.Calculus.Differentiation.LocalSobolev
public import PDE.Spaces.Sobolev.Calculus.Differentiation.GradientRepresentative

/-!
# Genuine smooth ambient Dirichlet data construct the actual translated weak equation

The actual native H1 prescribed datum is identified by its true value with
an ambient smooth function. Compact bounded-domain classical-to-weak
construction gives its actual H2 upgrade, with no supplied H2 certificate.
Every needed weak datum gradient is identified with the literal classical
gradient or classical Hessian row by native weak uniqueness. The genuine
H10 affine trace and prior true weak equation then construct the literal
centered position-dependent flux J(DV+Df)-J(Df) and actual L2 scalar forcing.
The PDE unknown remains only H1; all tests and integrability are retained.
Reuse: PDEAtlas Team Apache-2.0 local smooth Sobolev construction and weak
uniqueness; actual native shifted equation. New assembly: Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

theorem exists_actual_H2_datum_of_smooth_native_value {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (G1 : WkpSpaceOn n 1 2 Ω)
    (hG1 : (wkpBaseCoordinateCLM G1 : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω] f) :
    ∃ G2 : WkpSpaceOn n 2 2 Ω,
      lowerOrderCLM (by omega : 1 ≤ 2) G2=G1 ∧
      (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) G2) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        =ᵐ[domainMeasure n Ω] gradient f ∧
      ∀ i : Fin n,(wkpGradientCLM (partialDerivCLM i G2) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        =ᵐ[domainMeasure n Ω] gradient (PDE.partialDeriv i f) := by
  have hf2 : ContDiffOn ℝ (2 : ℕ) f Set.univ := (hf.of_le (by simp)).contDiffOn
  obtain ⟨G2,hG2⟩ := isLocallyWkpOn_of_contDiffOn isOpen_univ hf2 (2 : ENNReal)
    Ω hΩ hΩb.isCompact_closure (subset_univ _)
  have hLow : (wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1 ≤ 2) G2) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n Ω] f := by
    simpa only [baseRepresentative,wkpBaseCoordinateCLM_apply,lowerOrderCLM_apply] using! hG2
  have hEq : lowerOrderCLM (by omega : 1 ≤ 2) G2=G1 := by
    apply wkpBaseCoordinateCLM_injective hΩ
    exact Lp.ext (hLow.trans hG1.symm)
  refine ⟨G2,hEq,wkpGradientCLM_ae_eq_gradient_of_contDiffOn hΩ _
    ((hf.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffOn) hLow,?_⟩
  intro i
  have hBase : (wkpBaseCoordinateCLM (partialDerivCLM i G2) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n Ω] PDE.partialDeriv i f := by
    rw [native_first_field_base_eq_lower_coordinate]
    exact wkpCoordinate_ae_eq_partialDeriv_of_contDiffOn hΩ
      (lowerOrderCLM (by omega : 1 ≤ 2) G2) ((hf.of_le (by simp)).contDiffOn) hLow i
  have hFi : ContDiff ℝ (⊤ : ℕ∞) (PDE.partialDeriv i f) := by
    simpa only [PDE.iteratedPartialDeriv] using PDE.contDiff_top_iteratedPartialDeriv hf [i]
  exact wkpGradientCLM_ae_eq_gradient_of_contDiffOn hΩ (partialDerivCLM i G2)
    ((hFi.of_le (by simp)).contDiffOn) hBase

theorem exists_actual_native_smooth_datum_shifted_equation {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hJ : ContDiff ℝ 1 J)
    (C : ℝ≥0) (hLip : LipschitzWith C J)
    (f0 : EuclideanSpace ℝ (Fin n) → ℝ) (hf0 : ContDiff ℝ (⊤ : ℕ∞) f0)
    (G : WkpSpaceOn n 1 2 Ω)
    (hG : (wkpBaseCoordinateCLM G : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω] f0)
    (U : WkpSpaceOn n 1 2 Ω)
    (htrace : U-G ∈ wkp0SubmoduleOn (n := n) (k := 1) (p := 2) (Ω := Ω))
    (f : DerivLp n 2 Ω)
    (hweak : ∀ w : Wkp0SpaceOn n 1 2 Ω,
      Integrable (fun x => ⟪J (wkpGradientCLM U x),wkpGradientCLM (w : WkpSpaceOn n 1 2 Ω) x⟫_ℝ)
        (domainMeasure n Ω) ∧
      (∫ x,⟪J (wkpGradientCLM U x),wkpGradientCLM (w : WkpSpaceOn n 1 2 Ω) x⟫_ℝ ∂domainMeasure n Ω)=
        ∫ x,f x*wkpBaseCoordinateCLM (w : WkpSpaceOn n 1 2 Ω) x ∂domainMeasure n Ω) :
    ∃ (V : Wkp0SpaceOn n 1 2 Ω) (F : DerivLp n 2 Ω),
      (V : WkpSpaceOn n 1 2 Ω)=U-G ∧
      (F : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω]
        (fun x => f x+∑ i : Fin n,fderiv ℝ J (gradient f0 x) (gradient (PDE.partialDeriv i f0) x) i) ∧
      ∀ w : Wkp0SpaceOn n 1 2 Ω,
        Integrable (fun x => ⟪J (wkpGradientCLM (V : WkpSpaceOn n 1 2 Ω) x+gradient f0 x)-J (gradient f0 x),
          wkpGradientCLM (w : WkpSpaceOn n 1 2 Ω) x⟫_ℝ) (domainMeasure n Ω) ∧
        (∫ x,⟪J (wkpGradientCLM (V : WkpSpaceOn n 1 2 Ω) x+gradient f0 x)-J (gradient f0 x),
          wkpGradientCLM (w : WkpSpaceOn n 1 2 Ω) x⟫_ℝ ∂domainMeasure n Ω)=
            ∫ x,F x*wkpBaseCoordinateCLM (w : WkpSpaceOn n 1 2 Ω) x ∂domainMeasure n Ω := by
  obtain ⟨G2,hG2,hGrad,hHess⟩ := exists_actual_H2_datum_of_smooth_native_value hΩ hΩb f0 hf0 G hG
  have ht2 : U-lowerOrderCLM (by omega : 1 ≤ 2) G2 ∈ wkp0SubmoduleOn (n := n) (k := 1) (p := 2) (Ω := Ω) := by
    rw [hG2]
    exact htrace
  obtain ⟨V,F,hV,hF,hEquation⟩ := exists_actual_native_shifted_flux_equation hΩ hΩb J hJ C hLip G2 U ht2 f hweak
  refine ⟨V,F,?_,?_,?_⟩
  · simpa only [hG2] using hV
  · filter_upwards [hF,hGrad,ae_all_iff.mpr hHess] with x hx hgx hhx
    rw [hx,hgx]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by rw [hhx i])
  · intro w
    obtain ⟨hi,heq⟩ := hEquation w
    have hPair : (fun x => ⟪J (wkpGradientCLM (V : WkpSpaceOn n 1 2 Ω) x+
        wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) G2) x)-
          J (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) G2) x),
        wkpGradientCLM (w : WkpSpaceOn n 1 2 Ω) x⟫_ℝ) =ᵐ[domainMeasure n Ω]
        fun x => ⟪J (wkpGradientCLM (V : WkpSpaceOn n 1 2 Ω) x+gradient f0 x)-J (gradient f0 x),
          wkpGradientCLM (w : WkpSpaceOn n 1 2 Ω) x⟫_ℝ := by
      filter_upwards [hGrad] with x hx
      rw [hx]
    exact ⟨hi.congr hPair,(integral_congr_ae hPair).symm.trans heq⟩


end WeightedCalderon.CriticalRegularity
