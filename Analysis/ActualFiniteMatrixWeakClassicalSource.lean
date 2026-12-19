module
public import MatrixSourceClassical
/-! Finite-order C2 weak-to-classical matrix source equation.
The actual native L2 flux/AE/IBP proof is adapted from
MatrixSourceClassical (Codex AI) with
C1 coefficients and C2 scalar; no smoothness of higher orders
is inferred. Pinned PDEAtlas FluxEquation (Apache-2.0) and
Mathlib genuine Lp products are reused. Codex AI. -/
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

 theorem finite_matrix_weak_representative_classical_source
    (U : Set E) (hU : IsOpen U)
    (A : Fin n → Fin n → DerivLp n ∞ U)
    (a : Fin n → Fin n → E → ℝ)
    (ha : ∀ i j, ContDiff ℝ 1 (a i j))
    (hArep : ∀ i j, (A i j : E → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n U] a i j)
    (F : DerivLp n 2 U) (u : WkpSpaceOn n 1 2 U)
    (hu : IsInteriorWeakDivergenceSolution A F u)
    (v g : E → ℝ) (hv : ContDiff ℝ 2 v)
    (hrep : v =ᵐ[SobolevSpace.domainMeasure n U]
      (wkpBaseCoordinateCLM u : E → ℝ))
    (hg : ContinuousOn g U)
    (hF : (F : E → ℝ) =ᵐ[SobolevSpace.domainMeasure n U] g) :
    ∀ x ∈ U, -(Lop a v x) = g x := by
  let q (i : Fin n) : DerivLp n 2 U :=
    ∑ j : Fin n, A i j • wkpCoordinateCLM (singleDerivIndex n j) u
  let Q : E → E := fun x => WithLp.toLp 2
    (fun i => ∑ j : Fin n, a i j x * PDE.partialDeriv j v x)
  have hd (j : Fin n) : ContDiff ℝ 1 (PDE.partialDeriv j v) := by
    exact (hv.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hQ : ContDiffOn ℝ 1 Q U := by
    apply contDiffOn_piLp' 2
    intro i
    change ContDiffOn ℝ 1 (fun x => ∑ j : Fin n,
      a i j x * PDE.partialDeriv j v x) U
    exact ContDiffOn.sum (fun j _ => (ha i j).contDiffOn.mul (hd j).contDiffOn)
  have hgrad := smooth_representative_gradient_ae U hU u v
    (hv.contDiffOn.of_le (by norm_num)) hrep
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
