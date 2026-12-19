module

public import NativeShiftedFluxEquation
public import ApproximationCalculus
public import PDE.Spaces.Sobolev.Calculus.Differentiation.LocalSobolev
public import PDE.Spaces.Sobolev.Calculus.Differentiation.GradientRepresentative

/-!
# Actual C1 vector flux divergence and every genuine H10 test

Bounded-domain classical-to-weak construction supplies actual H1 scalar
flux-coordinate graphs and the actual L2 divergence.  Genuine H1/H10
integration by parts gives the literal divergence pairing on every
closure-defined H10 test.  No supplied weak-derivative graph, Green
identity, test-density certificate or weak equation is assumed.
Author: Codex AI.  Reuse: PDEAtlas Team Apache-2.0
local smooth Sobolev construction, actual weak derivative uniqueness and
H10 integration by parts; Mathlib finite L2 vector pairing.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

theorem exists_actual_L2_divergence_of_contDiff_flux
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hF : ContDiff ℝ 1 F) :
    ∃ D : DerivLp n 2 Ω,
      (D : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω] Profile.euclideanDivergence F ∧
      ∀ w : Wkp0SpaceOn n 1 2 Ω,
        Integrable (fun x => ⟪F x,wkpGradientCLM (w : WkpSpaceOn n 1 2 Ω) x⟫_ℝ)
          (domainMeasure n Ω) ∧
        (∫ x,⟪F x,wkpGradientCLM (w : WkpSpaceOn n 1 2 Ω) x⟫_ℝ ∂domainMeasure n Ω)=
          -⟪D,baseCoordCLM w⟫_ℝ := by
  classical
  have hFi (i : Fin n) : ContDiff ℝ 1 (fun x => F x i) := by
    simpa only [Function.comp_def,Profile.waveCoordinate_apply] using!
      (Profile.waveCoordinate i).contDiff.comp hF
  have hQi (i : Fin n) : ∃ Q : WkpSpaceOn n 1 2 Ω,
      (wkpBaseCoordinateCLM Q : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω] fun x => F x i := by
    obtain ⟨Q,hQ⟩ := isLocallyWkpOn_of_contDiffOn isOpen_univ (hFi i).contDiffOn (2 : ENNReal)
      Ω hΩ hΩb.isCompact_closure (subset_univ _)
    exact ⟨Q,hQ⟩
  choose Q hQ using hQi
  have hDQ (i j : Fin n) : (wkpCoordinateCLM (singleDerivIndex n j) (Q i) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n Ω] PDE.partialDeriv j (fun x => F x i) :=
    wkpCoordinate_ae_eq_partialDeriv_of_contDiffOn hΩ (Q i) (hFi i).contDiffOn (hQ i) j
  let D : DerivLp n 2 Ω := ∑ i,wkpCoordinateCLM (singleDerivIndex n i) (Q i)
  let q := Lp.euclideanTuple (fun i => wkpBaseCoordinateCLM (Q i))
  have hq : (q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[domainMeasure n Ω] F := by
    filter_upwards [Lp.euclideanTuple_apply_ae (fun i => wkpBaseCoordinateCLM (Q i)),ae_all_iff.mpr hQ] with x hx hQx
    exact PiLp.ext (fun i => (hx i).trans (hQx i))
  refine ⟨D,?_,?_⟩
  · filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      (fun i => wkpCoordinateCLM (singleDerivIndex n i) (Q i)),ae_all_iff.mpr (fun i => hDQ i i)] with x hx hDx
    change (∑ i,wkpCoordinateCLM (singleDerivIndex n i) (Q i)) x=_
    rw [hx]
    unfold Profile.euclideanDivergence
    apply Finset.sum_congr rfl
    intro i _
    rw [hDx i]
    simp only [PDE.partialDeriv,PDE.iteratedPartialDeriv,EuclideanSpace.basisFun_apply]
  · intro w
    have hPair : (fun x => ⟪q x,wkpGradientCLM (w : WkpSpaceOn n 1 2 Ω) x⟫_ℝ) =ᵐ[domainMeasure n Ω]
        fun x => ⟪F x,wkpGradientCLM (w : WkpSpaceOn n 1 2 Ω) x⟫_ℝ := by
      filter_upwards [hq] with x hx
      rw [hx]
    have hIBP (i : Fin n) : ⟪wkpBaseCoordinateCLM (Q i),derivCoordCLM i w⟫_ℝ=
        -⟪wkpCoordinateCLM (singleDerivIndex n i) (Q i),baseCoordCLM w⟫_ℝ := by
      have hw : HasWeakDerivativeOn Ω [i] (wkpBaseCoordinateCLM (Q i))
          (wkpCoordinateCLM (singleDerivIndex n i) (Q i)) := by
        simpa only [singleDerivIndex_toList,wkpBaseCoordinateCLM_apply,wkpCoordinateCLM_apply] using
          (Q i).property (singleDerivIndex n i)
      have ht := weakDerivative_integrationByParts_H10 i (wkpBaseCoordinateCLM (Q i))
        (wkpCoordinateCLM (singleDerivIndex n i) (Q i)) hw w
      linarith
    refine ⟨(L2.integrable_inner (𝕜 := ℝ) q (wkpGradientCLM (w : WkpSpaceOn n 1 2 Ω))).congr hPair,?_⟩
    rw [← integral_congr_ae hPair,← L2.inner_def]
    change ⟪Lp.euclideanTuple (fun i => wkpBaseCoordinateCLM (Q i)),
      Lp.euclideanTuple (fun i => derivCoordCLM i w)⟫_ℝ=_
    rw [Lp.inner_euclideanTuple]
    simp only [hIBP,Finset.sum_neg_distrib,D,sum_inner]

end WeightedCalderon.CriticalRegularity
