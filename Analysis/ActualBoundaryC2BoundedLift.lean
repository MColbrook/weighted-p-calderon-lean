module
public import ActualBoundarySmoothCoordinates
public import QuantitativeC2HolderSupportedPullback
public import ActualC2HolderFiniteSumNorm
import Mathlib.Tactic
/-! A bounded ACTUAL compact ambient scalar lift for the FULL boundary
C2,alpha norm. Genuine trace-atlas cutoffs and chart maps are fixed before
every unknown boundary function; all chart/cutoff jet budgets are derived.
The lift retains its exact entire-frontier values. Codex AI
Codex AI. No C3 regularity of the unknown is used. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set SobolevSpace SobolevSpace.Trace.C1
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open SobolevSpace.Boundary.C1ExtensionAtlas.DerivedCutoffs
open scoped ContDiff NNReal
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_boundary_C2_bounded_scalar_lift
    {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))}
    [A : Boundary.C1ExtensionAtlas (m+1) Ω]
    (he : ∀ i : Fin A.N,ContDiff ℝ ∞ (A.chart i))
    (a : ℝ≥0) (ha : a ≤ 1) :
    ∃ K : ℝ,0 < K ∧ ∀ f : ActualBoundaryC2Holder (A := A) (Ω := Ω) a,
      ∃ v : ActualBoundedC2Holder (E := EuclideanSpace ℝ (Fin (m+1))) (F := ℝ) a,
        v.1=actualBoundaryCoordinateLift (A := A) f.1 ∧ HasCompactSupport v.1 ∧
        (∀ P : frontier Ω,v.1 P=f.1 P) ∧
        actualC2HolderNorm v ≤ K*actualBoundaryC2HolderNorm f := by
  classical
  have hOp (i : Fin A.N) := exists_actual_C2_holder_supported_pullback_bound
    (pullbackSupportCutoff (n := m+1) (Ω := Ω) i).toFun
    (pullbackSupportCutoff (n := m+1) (Ω := Ω) i).contDiff
    (pullbackSupportCutoff (n := m+1) (Ω := Ω) i).hasCompactSupport
    (fun x => flatProjection (A.chart i x))
    ((flatProjectionContinuousLinearMap (n := m)).contDiff.comp (he i)) a ha
  choose K hK hOp using hOp
  let B : ℝ := 1+∑ i : Fin A.N,K i
  have hSum : 0 ≤ ∑ i : Fin A.N,K i :=
    Finset.sum_nonneg (fun i _ => (hK i).le)
  have hKB (i : Fin A.N) : K i ≤ B :=
    (Finset.single_le_sum (fun j _ => (hK j).le) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  refine ⟨B,by dsimp only [B];linarith only [hSum],?_⟩
  intro f
  have hPieces (i : Fin A.N) := hOp i (actualBoundaryC2HolderFrame f i)
  choose v hvEq _hvComp hvNorm using hPieces
  obtain ⟨V,hVsum,hVnorm⟩ := exists_actual_C2_holder_finite_sum_norm_bound a v
  have hFormula : V.1=actualBoundaryCoordinateLift (A := A) f.1 := by
    rw [hVsum]
    funext x
    change (∑ i : Fin A.N,(v i).1 x)=∑ i : Fin A.N,_
    apply Finset.sum_congr rfl
    intro i _
    exact congrFun (hvEq i) x
  refine ⟨V,hFormula,?_,?_,?_⟩
  · rw [hFormula]
    exact actual_boundary_coordinate_lift_hasCompactSupport (A := A) f.1
  · intro P
    rw [hFormula]
    exact actual_boundary_coordinate_lift_restrict (A := A) f.1 P
  · calc
      _≤∑ i : Fin A.N,actualC2HolderNorm (v i) := hVnorm
      _≤∑ i : Fin A.N,K i*actualC2HolderNorm (actualBoundaryC2HolderFrame f i) :=
        Finset.sum_le_sum (fun i _ => hvNorm i)
      _≤∑ i : Fin A.N,B*actualC2HolderNorm (actualBoundaryC2HolderFrame f i) :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hKB i)
          (actualC2HolderNorm_nonneg _))
      _=_ := by rw [←Finset.mul_sum];rfl

end WeightedCalderon.CriticalRegularity
