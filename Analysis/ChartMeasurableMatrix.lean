module

public import ChartH1PhysicalGradient
public import ChartFluxExtension
public import PDE.Spaces.Sobolev.Extension.Lp.ZeroExtension

/-!
# Constructed measurable linear Piola matrices

The physical matrix is genuinely L-infinity; no derivative of it is assumed.
Actual bounded chart pullback, continuous bounded Jacobian factors and finite
products prove that the literal matrix det(Dinv)*DE*B*DE-adjoint is L-infinity
on the restricted target. True zero extension constructs actual coefficient
classes on the entire halfspace, with proved exact representatives on the
chart. No ellipticity outside the chart is claimed; later hard-tail one-test
localization supplies a fixed positive matrix off its actual active core.
Author: Codex AI; reuse PDEAtlas Team Apache-2.0 actual
bounded Lp pullback/zero extension and Mathlib genuine MemLp algebra.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.WeakChangeOfVariables
open scoped ENNReal NNReal RealInnerProductSpace Sobolev ContDiff Distributions

set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false

 def physicalPiolaMatrix {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (B : Fin n → Fin n → DerivLp n ∞ Ω) (y : EuclideanSpace ℝ (Fin n)) (i j : Fin n) : ℝ :=
    |(fderiv ℝ (fun z => e.symm z) y).det| * ∑ r : Fin n,∑ s : Fin n,
      (fderiv ℝ (fun x => e x) (e.symm y) (EuclideanSpace.single r 1)) i *
        B r s (e.symm y)*(fderiv ℝ (fun x => e x) (e.symm y) (EuclideanSpace.single s 1)) j

 theorem physicalPiolaMatrix_memLp_target {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : SobolevSpace.Boundary.C1ExtensionAtlas n Ω) (a : Fin A.N)
    (B : Fin n → Fin n → DerivLp n ∞ Ω) (i j : Fin n) :
    let E := SobolevSpace.Boundary.C1ExtensionAtlas.Charts.chartOnΩ (Ω := Ω) a
    MemLp (fun y => physicalPiolaMatrix (A.chart a) B y i j) ∞ (domainMeasure n E.target) := by
  let E := SobolevSpace.Boundary.C1ExtensionAtlas.Charts.chartOnΩ (Ω := Ω) a
  have hsource : E.source ⊆ Ω := fun _ hx => hx.2
  have htarget : E.target ⊆ (A.chart a).target := fun _ hx => hx.1
  have hbounded : Bornology.IsBounded E.target := (A.chart_target_bounded a).subset htarget
  have hcomp (r s : Fin n) : MemLp (fun y => B r s ((A.chart a).symm y)) ∞
      (domainMeasure n E.target) := by
    exact memLp_comp_partialHomeomorph_on_bounded_chart (E := E.symm)
      (A.chart_symm_contDiff a) (A.chart_contDiff a) (A.bounded.subset hsource)
      ((Lp.memLp (B r s)).mono_measure (domainMeasure_le hsource))
  have hdc (r k : Fin n) : Continuous (fun y =>
      (fderiv ℝ (fun x => A.chart a x) ((A.chart a).symm y) (EuclideanSpace.single r 1)) k) :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp
      ((((A.chart_contDiff a).continuous_fderiv (by norm_num)).comp
        (A.chart_symm_contDiff a).continuous).clm_apply continuous_const)
  have hd (r k : Fin n) : MemLp (fun y =>
      (fderiv ℝ (fun x => A.chart a x) ((A.chart a).symm y) (EuclideanSpace.single r 1)) k) ∞
      (domainMeasure n E.target) := memLp_top_on_bounded_of_continuous hbounded (hdc r k)
  have hjc : Continuous (fun y => |(fderiv ℝ (fun z => (A.chart a).symm z) y).det|) :=
    (ContinuousLinearMap.continuous_det.comp ((A.chart_symm_contDiff a).continuous_fderiv (by norm_num))).abs
  have hj : MemLp (fun y => |(fderiv ℝ (fun z => (A.chart a).symm z) y).det|) ∞
      (domainMeasure n E.target) := memLp_top_on_bounded_of_continuous hbounded hjc
  exact hj.fun_mul (r := (∞ : ENNReal)) (memLp_finsetSum Finset.univ fun r _ =>
    memLp_finsetSum Finset.univ fun s _ =>
      ((hd r i).fun_mul (r := (∞ : ENNReal)) (hcomp r s)).fun_mul (r := (∞ : ENNReal)) (hd s j))

 theorem exists_actual_chartMatrix_extension {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : SobolevSpace.Boundary.C1ExtensionAtlas n Ω) (a : Fin A.N)
    (B : Fin n → Fin n → DerivLp n ∞ Ω) :
    ∃ C : Fin n → Fin n → DerivLp n ∞ (HalfSpace.upper n),
      ∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),y ∈ (A.chart a).target →∀ i j,
        C i j y=physicalPiolaMatrix (A.chart a) B y i j := by
  classical
  let E := SobolevSpace.Boundary.C1ExtensionAtlas.Charts.chartOnΩ (Ω := Ω) a
  let g (i j : Fin n) := (physicalPiolaMatrix_memLp_target A a B i j).toLp
    (fun y => physicalPiolaMatrix (A.chart a) B y i j)
  let z (i j : Fin n) := SobolevSpace.Extension.Lp.zeroExtendLp E.open_target.measurableSet (g i j)
  let C (i j : Fin n) := restrictDerivLp (p := ∞) (subset_univ (HalfSpace.upper n)) (z i j)
  refine ⟨C,?_⟩
  have hrep (i j : Fin n) : (z i j : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n E.target] fun y => physicalPiolaMatrix (A.chart a) B y i j :=
    (SobolevSpace.Extension.Lp.zeroExtendLp_agree_ae E.open_target.measurableSet (g i j)).trans
      (MemLp.coeFn_toLp _)
  have himp (i j : Fin n) := (ae_restrict_iff' E.open_target.measurableSet).mp (hrep i j)
  filter_upwards [ae_all_iff.2 (fun i => ae_all_iff.2 (fun j => ae_restrict_of_ae (himp i j))),
    ae_all_iff.2 (fun i => ae_all_iff.2 (fun j => restrictDerivLp_apply_ae (p := ∞)
      (subset_univ (HalfSpace.upper n)) (z i j))),
    ae_restrict_mem (μ := volume) (HalfSpace.measurableSet_upper n)] with y hrep hres hyupper hyT i j
  have hyE : y ∈ E.target := by
    rw [SobolevSpace.Boundary.C1ExtensionAtlas.Charts.chartOnΩ_target_eq_target_inter_upper]
    exact ⟨hyT,hyupper⟩
  exact (hres i j).trans (hrep i j hyE)

end WeightedCalderon.CriticalRegularity
