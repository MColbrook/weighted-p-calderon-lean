module
public import ActualBootstrapChartFluxGeometry
public import ActualJointLinearFiniteHolderReadings
public import ActualSmoothShiftedChartSourceJoint
public import ActualFiniteOrderCoordinateJetHolder
/-! Literal original-chart finite Ck/top-jet Holder matrix and load fields
from the ACTUAL Ck reading of the SAME chart gradient. All joint functions,
scalar cutoffs, matching rooms and budgets are constructed. This is the
coefficient propagation step of the genuine induction, not a premise that
these coefficients or loads are regular. Original noncritical positivity
and source signs are preserved. Codex AI; attributed reviewed
project actual finite chain and chart/flux proofs. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set MeasureTheory Metric Filter SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity
open WeightedCalderon.WeakProblem
open scoped NNReal ENNReal InnerProductSpace ContDiff Sobolev Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 22000000
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩
local notation "X" => Space (m+1)

theorem exists_actual_bootstrap_chart_finite_holder_linear_data
    (r : ℕ) (D : SmoothBoundedDomain (m+1)) (p : ℝ) (hp : 1 < p)
    (F f0 b : X → ℝ) (hF : ContDiff ℝ 1 F)
    (hf0 : ContDiff ℝ ∞ f0) (hb : ContDiff ℝ ∞ b)
    (U G : WkpSpaceOn (m+1) 1 2 (D.carrier : Set X)) (P : X)
    (s : OriginalNoncriticalChartBootstrapState D p F f0 b U G P)
    (w : X → ℝ)
    (hwEq : w=(fun y => s.η.toFun y*(F ((s.atlas.chart s.index).symm y)-
      f0 ((s.atlas.chart s.index).symm y))))
    (ρ : ℝ) (hρ : 0 < ρ) (hρR : ρ ≤ s.R/64)
    (a CG : ℝ≥0) (ha : 0 < a) (ha1 : a < 1)
    (Gh : X → X) (hGh : ContDiff ℝ r Gh)
    (hGH : HolderOnWith CG a (iteratedFDeriv ℝ r Gh)
      (closedBall ((s.atlas.chart s.index) P) ρ∩{x | 0 ≤ x (Fin.last m)}))
    (hGEq : EqOn Gh (gradient w)
      (closedBall ((s.atlas.chart s.index) P) ρ∩{x | 0 ≤ x (Fin.last m)}))
    (k : Fin (m+1)) :
    ∃ (A : Fin (m+1) → Fin (m+1) → X → ℝ)
      (L : Fin (m+1) → X → ℝ) (C : ℝ≥0),
      (∀ i j,ContDiff ℝ r (A i j) ∧
        HolderOnWith C a (iteratedFDeriv ℝ r (A i j))
          (closedBall ((s.atlas.chart s.index) P) ρ∩{x | 0 ≤ x (Fin.last m)}) ∧
        EqOn (A i j) (fun y => fderiv ℝ
          (actualCenteredChartFlux (s.atlas.chart s.index) s.J (gradient f0))
          (y,gradient w y) (0,EuclideanSpace.single j 1) i)
          (closedBall ((s.atlas.chart s.index) P) ρ∩{x | 0 ≤ x (Fin.last m)})) ∧
      (∀ i,ContDiff ℝ r (L i) ∧
        HolderOnWith C a (iteratedFDeriv ℝ r (L i))
          (closedBall ((s.atlas.chart s.index) P) ρ∩{x | 0 ≤ x (Fin.last m)}) ∧
        EqOn (L i) (fun y => -fderiv ℝ
          (actualCenteredChartFlux (s.atlas.chart s.index) s.J (gradient f0))
          (y,gradient w y) (EuclideanSpace.single k 1,0) i-
          (if i=k then inverseChartJacobianWeight (s.atlas.chart s.index) y*
            actualClassicalShiftedSource s.J b f0
              ((s.atlas.chart s.index).symm y,gradient F ((s.atlas.chart s.index).symm y))
           else 0))
          (closedBall ((s.atlas.chart s.index) P) ρ∩{x | 0 ≤ x (Fin.last m)})) ∧
      ∀ y ∈ closedBall ((s.atlas.chart s.index) P) ρ∩{x | 0 ≤ x (Fin.last m)},
        Matrix.PosDef (fun i j => A i j y) := by
  classical
  let E := s.atlas.chart s.index
  let P0 := E P
  let H := {x : X | 0 ≤ x (Fin.last m)}
  let K := closedBall P0 ρ∩H
  have hHalfClosed : IsClosed H :=
    isClosed_le continuous_const
      (PiLp.continuous_apply (p := 2) (β := fun _ : Fin (m+1) => ℝ) (Fin.last m))
  have hKC : IsClosed K := isClosed_closedBall.inter hHalfClosed
  have hK : IsCompact K := (isCompact_closedBall P0 ρ).of_isClosed_subset hKC inter_subset_left
  have hHalfConv : Convex ℝ H := by
    intro x hx y hy c d hc hd hcd
    change 0 ≤ (c • x+d • y) (Fin.last m)
    simpa only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] using
      add_nonneg (mul_nonneg hc hx) (mul_nonneg hd hy)
  have hConv : Convex ℝ K := (convex_closedBall P0 ρ).inter hHalfConv
  have hKOld : K ⊆ s.K := by
    intro y hy
    apply s.halfwindow
    refine ⟨?_,?_⟩
    · simpa [H,PDE.Common.lastIndex,Fin.last] using hy.2
    · have hd : dist y P0 ≤ ρ := hy.1
      change dist y P0 < 4*s.R
      linarith only [hd,hρR,s.R_pos]
  have hKχ : ∀ y ∈ K,y ∈ tsupport s.χ.toFun := by
    intro y hy
    apply subset_tsupport s.χ.toFun
    change s.χ.toFun y ≠ 0
    rw [s.inner_one y (s.K_subset (hKOld hy))]
    exact one_ne_zero
  have hKT : K ⊆ E.target := fun y hy => s.inner_support (hKχ y hy)
  let g : X → X × X := fun y => (y,Gh y)
  have hg : ContDiff ℝ r g := contDiff_id.prodMk hGh
  obtain ⟨MI,CI,_,hIH⟩ :=
    exists_actual_Ck_succ_compact_convex_jet_holder_budgets
      r K hK hConv (fun y : X => y) contDiff_id a ha1.le
  have hId : HolderOnWith CI a (iteratedFDeriv ℝ r (fun y : X => y)) K :=
    hIH r le_rfl
  have hDg : HolderOnWith (CI+CG) a (iteratedFDeriv ℝ r g) K :=
    actual_holder_iteratedFDeriv_product r K (fun y : X => y) Gh
      contDiff_id hGh CI CG a hId hGH
  let B := actualCenteredChartFlux E s.J (gradient f0)
  let fJoint := actualShiftedChartSourceJoint E s.J b f0
  let O := E.target ×ˢ (univ : Set X)
  have hO : IsOpen O := E.open_target.prod isOpen_univ
  have hdGrad : ContDiff ℝ ∞ (gradient f0) :=
    (InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv.contDiff.comp
      (hf0.fderiv_right (m := ∞) (by simp))
  have hB : ContDiffOn ℝ ∞ B O :=
    actual_centered_chart_flux_joint_smooth_on_target E s.chart_smooth s.inverse_smooth
      s.J (gradient f0) s.flux_smooth hdGrad
  have hfJoint : ContDiffOn ℝ ∞ fJoint O :=
    actual_shifted_chart_source_joint_smooth_on_target E s.chart_smooth s.inverse_smooth
      s.J b f0 s.flux_smooth hb hf0
  have hRange : MapsTo g K O := fun y hy => ⟨hKT hy,mem_univ _⟩
  obtain ⟨A,L,C,V,hV,hKV,hMap,hAP,hLP⟩ :=
    exists_actual_finite_holder_joint_linear_data_readings r K hK hConv g hg (CI+CG) a ha ha1.le hDg
      B fJoint O hO hB hfJoint hRange k
  have hAValue : ∀ i j,EqOn (A i j) (fun y =>
      fderiv ℝ B (y,gradient w y) (0,EuclideanSpace.single j 1) i) K := by
    intro i j y hy
    simpa only [actualJointStateCoefficient,Function.comp_def,g,hGEq hy] using
      (hAP i j).2.2 (hKV hy)
  have hSourceRead (y : X) (hy : y ∈ K) :
      fJoint (y,gradient w y)=inverseChartJacobianWeight E y*
        actualClassicalShiftedSource s.J b f0 (E.symm y,gradient F (E.symm y)) := by
    rw [hwEq]
    exact actual_shifted_chart_source_joint_on_classical_cutoff_core E
      (s.chart_smooth.of_le (by simp)) (s.inverse_smooth.of_le (by simp))
      s.J b f0 F hF (hf0.of_le (by simp)) s.η.toFun y (hKT hy) (s.actual_core y (hKχ y hy))
  have hLValue : ∀ i,EqOn (L i) (fun y =>
      -fderiv ℝ B (y,gradient w y) (EuclideanSpace.single k 1,0) i-
      (if i=k then inverseChartJacobianWeight E y*
        actualClassicalShiftedSource s.J b f0 (E.symm y,gradient F (E.symm y)) else 0)) K := by
    intro i y hy
    simpa only [actualJointTangentialLoad,Function.comp_def,g,hGEq hy,hSourceRead y hy] using
      (hLP i).2.2 (hKV hy)
  refine ⟨A,L,C,?_,?_,?_⟩
  · intro i j
    exact ⟨(hAP i j).1,(hAP i j).2.1,hAValue i j⟩
  · intro i
    exact ⟨(hLP i).1,(hLP i).2.1,hLValue i⟩
  · intro y hy
    have hMatrix : (fun i j => A i j y)=
        (fun i j => fderiv ℝ B (y,gradient w y) (0,EuclideanSpace.single j 1) i) := by
      funext i j
      exact hAValue i j hy
    rw [hMatrix]
    exact (actual_bootstrap_chart_normal_flux_geometry_on_core D p hp F f0 b hF hf0
      U G P s w hwEq y (hKOld hy)).2.1

end WeightedCalderon.CriticalRegularity
