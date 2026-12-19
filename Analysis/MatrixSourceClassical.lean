module

public import ClassicalTensorSource
public import MatrixSourceSmoothTest
public import MatrixInteriorJets

/-! True weak-to-classical source equation for arbitrary native smooth matrices.
The real L2 flux rows are constructed by the original bounded coefficient
multiplication action. AE gradient uniqueness identifies their representatives;
actual all-H10 source pairings and pinned PDEAtlas FluxEquation then identify
the literal classical negative divergence. No source equation is a certificate.
AI-author Codex AI; reuses PDEAtlas Team (Apache-2.0),
Mathlib Lp pairings, and the accepted generic smooth-gradient bridge. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

@[expose] public section
noncomputable section

namespace WeightedCalderon.DistributionRegularity

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev ContDiff Distributions InnerProductSpace
open SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.LinearizedLocal
open CalderonN CalderonN.Elliptic

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

 theorem matrix_weak_representative_classical_source
    (U : Set E) (hU : IsOpen U)
    (A : Fin n → Fin n → DerivLp n ∞ U)
    (a : Fin n → Fin n → E → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) U)
    (hArep : ∀ i j, (A i j : E → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n U] a i j)
    (F : DerivLp n 2 U) (u : WkpSpaceOn n 1 2 U)
    (hu : IsInteriorWeakDivergenceSolution A F u)
    (v g : E → ℝ) (hv : ContDiffOn ℝ ∞ v U)
    (hrep : v =ᵐ[SobolevSpace.domainMeasure n U]
      (wkpBaseCoordinateCLM u : E → ℝ))
    (hg : ContinuousOn g U)
    (hF : (F : E → ℝ) =ᵐ[SobolevSpace.domainMeasure n U] g) :
    ∀ x ∈ U, -(Lop a v x) = g x := by
  let q (i : Fin n) : DerivLp n 2 U :=
    ∑ j : Fin n, A i j • wkpCoordinateCLM (singleDerivIndex n j) u
  let Q : E → E := fun x => WithLp.toLp 2
    (fun i => ∑ j : Fin n, a i j x * PDE.partialDeriv j v x)
  have hd (j : Fin n) : ContDiffOn ℝ ∞ (PDE.partialDeriv j v) U := by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn
      (NonlinearRegularity.gradient_contDiffOn_infty U hU v hv)
    change ContDiffOn ℝ ∞ (fun x => gradient v x j) U at h
    simpa only [PDE.gradient_apply_eq_partialDeriv] using h
  have hQ : ContDiffOn ℝ ∞ Q U := by
    apply contDiffOn_piLp' 2
    intro i
    change ContDiffOn ℝ ∞ (fun x => ∑ j : Fin n,
      a i j x * PDE.partialDeriv j v x) U
    exact ContDiffOn.sum (fun j _ => (ha i j).mul (hd j))
  have hgrad := smooth_representative_gradient_ae U hU u v
    (hv.of_le (by simp)) hrep
  have hrow (j : Fin n) :
      (wkpCoordinateCLM (singleDerivIndex n j) u : E → ℝ)
        =ᵐ[SobolevSpace.domainMeasure n U] PDE.partialDeriv j v := by
    filter_upwards [hgrad,wkpGradientCLM_apply_ae u] with x hx hcoords
    exact (hcoords j).symm.trans
      ((congrArg (fun z : E => z j) hx).trans
        (PDE.gradient_apply_eq_partialDeriv v x j))
  have hq (i : Fin n) : (q i : E → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n U] fun x => Q x i := by
    have hmul (j : Fin n) :
        ((A i j • wkpCoordinateCLM (singleDerivIndex n j) u : DerivLp n 2 U) : E → ℝ)
          =ᵐ[SobolevSpace.domainMeasure n U]
            fun x => a i j x * PDE.partialDeriv j v x := by
      have hm := mulLpLeft_apply_ae (p := 2) (A i j)
        (wkpCoordinateCLM (singleDerivIndex n j) u)
      simp only [mulLpLeft_apply] at hm
      filter_upwards [hm,hArep i j,hrow j] with x hx ha hd
      rw [hx,ha,hd]
    filter_upwards [Lp.coeFn_finsetSum Finset.univ
      (fun j : Fin n => A i j • wkpCoordinateCLM (singleDerivIndex n j) u),
      ae_all_iff.mpr hmul] with x hx hm
    change (∑ j : Fin n, A i j • wkpCoordinateCLM (singleDerivIndex n j) u) x =
      ∑ j : Fin n, a i j x * PDE.partialDeriv j v x
    rw [hx]
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl (fun j _ => hm j)
  have hpair (W : H¹₀(U)) :
      (∑ i, ⟪q i,derivCoordCLM i W⟫_ℝ) = ⟪F,baseCoordCLM W⟫_ℝ := by
    have he := hu.equation W
    change (∑ i : Fin n, ∑ j : Fin n,
      ⟪A i j • wkpCoordinateCLM (singleDerivIndex n j) u,
        derivCoordCLM i W⟫_ℝ) = ⟪F,baseCoordCLM W⟫_ℝ at he
    simpa only [q,sum_inner] using he
  have hout := neg_divergence_eq_of_flux_pairing hU q F hpair
    (hQ.of_le (by simp)) hq hg hF
  exact hout


end WeightedCalderon.DistributionRegularity
end
