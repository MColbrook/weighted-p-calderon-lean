module
public import ActualBoundaryC2BoundedLift
import Mathlib.Tactic
/-! BOUNDED comparison of the actual FULL boundary C2,alpha norms for any
two genuine smooth trace atlases. This derives both membership transfer and
a constant BEFORE EVERY unknown boundary function. Actual compact scalar
lifting and supported fixed smooth chart pullbacks keep the unknown only C2.
No atlas-equivalence or extension estimate certificate is assumed.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set SobolevSpace SobolevSpace.Trace.C1
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open scoped ContDiff NNReal
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_boundary_C2_change_atlas_norm_bound
    {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))}
    (A B : Boundary.C1ExtensionAtlas (m+1) Ω)
    (hA : ∀ i : Fin A.N,ContDiff ℝ ∞ (A.chart i))
    (hBInv : ∀ i : Fin B.N,ContDiff ℝ ∞ (B.chart i).symm)
    (a : ℝ≥0) (ha : a ≤ 1) :
    ∃ K : ℝ,0 < K ∧ ∀ f : ActualBoundaryC2Holder (A := A) (Ω := Ω) a,
      ∃ v : ActualBoundaryC2Holder (A := B) (Ω := Ω) a,
        v.1=f.1 ∧ actualBoundaryC2HolderNorm (A := B) v ≤ K*actualBoundaryC2HolderNorm (A := A) f := by
  classical
  obtain ⟨KA,hKA,hLift⟩ := exists_actual_boundary_C2_bounded_scalar_lift (A := A) hA a ha
  let χ (i : Fin B.N) := actualBoundaryLocalizedCoordinate (A := B)
    (fun _ : frontier Ω => (1 : ℝ)) i
  have hχ (i : Fin B.N) : ContDiff ℝ ∞ (χ i) :=
    actual_smooth_boundary_function_of_ambient (A := B) hBInv (fun _ => 1) contDiff_const i
  have hχc (i : Fin B.N) : HasCompactSupport (χ i) :=
    actual_boundary_localized_coordinate_hasCompactSupport (A := B) _ i
  have hOperators (i : Fin B.N) := exists_actual_C2_holder_supported_pullback_bound
    (χ i) (hχ i) (hχc i) (chartBoundaryParametrization (hΩ := B) i)
    (WeightedCalderon.GreenSource.smooth_chartBoundaryParametrization (A := B) i (hBInv i)) a ha
  choose K hK hOperators using hOperators
  let CB : ℝ := 1+∑ i : Fin B.N,K i
  have hCB : 0 < CB := by
    have hNN : 0 ≤ ∑ i : Fin B.N,K i := Finset.sum_nonneg (fun i _ => (hK i).le)
    dsimp only [CB]
    linarith only [hNN]
  refine ⟨CB*KA,mul_pos hCB hKA,?_⟩
  intro f
  obtain ⟨F,hFEq,hFc,hRead,hFNorm⟩ := hLift f
  have hPieces (i : Fin B.N) := hOperators i F
  choose v hvEq _hvc hvNorm using hPieces
  have hRaw : (fun P : frontier Ω => F.1 P)=f.1 := funext hRead
  have hCoord (i : Fin B.N) : actualBoundaryLocalizedCoordinate (A := B) f.1 i=(v i).1 := by
    have hFormula : actualBoundaryLocalizedCoordinate (A := B) f.1 i=
        fun y => χ i y*F.1 (chartBoundaryParametrization (hΩ := B) i y) := by
      rw [←hRaw,actual_boundary_localized_ambient_restriction (A := B)]
      dsimp only [χ]
      rw [actual_boundary_localized_ambient_restriction (A := B) (fun _ => (1 : ℝ)) i]
      funext y
      simp only [mul_one,mul_assoc]
    exact hFormula.trans (hvEq i).symm
  let V : ActualBoundaryC2Holder (A := B) (Ω := Ω) a :=
    ⟨f.1,fun i => by
      rw [hCoord i]
      exact ⟨(v i).2.1,(v i).2.2.2⟩⟩
  have hFrame (i : Fin B.N) : actualBoundaryC2HolderFrame (A := B) V i=v i := by
    apply Subtype.ext
    exact hCoord i
  refine ⟨V,rfl,?_⟩
  change (∑ i : Fin B.N,actualC2HolderNorm (actualBoundaryC2HolderFrame (A := B) V i))≤_
  simp_rw [hFrame]
  calc
    _≤∑ i : Fin B.N,K i*actualC2HolderNorm F :=
      Finset.sum_le_sum (fun i _ => hvNorm i)
    _=(∑ i : Fin B.N,K i)*actualC2HolderNorm F := by rw [Finset.sum_mul]
    _≤CB*actualC2HolderNorm F :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (actualC2HolderNorm_nonneg F)
    _≤CB*(KA*actualBoundaryC2HolderNorm (A := A) f) :=
      mul_le_mul_of_nonneg_left hFNorm hCB.le
    _=_ := by ring

end WeightedCalderon.CriticalRegularity
