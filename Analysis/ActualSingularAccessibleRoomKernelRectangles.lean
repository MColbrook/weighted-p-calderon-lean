module
public import ActualRegularNeighborhoodMetricModel
public import ActualSingularFullSourceRegularResidual
public import MatchedPhysicalSourceKernelRectangle
public import ActualCompactPositiveMetricModel
public import MetricConductivitySmooth
public import MatchedPhysicalCollarResidual
public import MatrixSameCutoffSymmetry

/-! No ambient nonzero vector extension is required. Compactness of the
ACTUAL regularNeighborhood constructs the floor ONLY on D intersect W.
This preserves every exterior point and reuses the accepted Native rectangle
proof with its original attribution. New generalization: Codex AI
Codex AI.

SAME arbitrary enlarged singular source: its literal FULL global constrained
H01 variational law implies the actual smooth-matrix residual equation on ANY
positive-gradient mixed interior/exterior room. Actual exterior coefficient
matching is explicit and is discharged by the selected collar geometry. The matching globally smooth SPD extension and
native uniform ellipticity are genuine mathematical data/conclusions. This is
the local analytic bridge used to extend the SELECTED coupled Green source
through the original regular component; no canonical-source substitution.
Codex AI; actual regular-test admissibility and
physical matrix-test/H01 density proofs by Codex AI
are reused with their existing attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric
open Set Filter MeasureTheory TopologicalSpace
open scoped ENNReal Sobolev InnerProductSpace Distributions ContDiff
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (0 < m+1)]

theorem exists_actual_singular_accessible_room_kernel_rectangle
    (D Dhat : SmoothBoundedDomain (m+1)) (O : Opens (Space (m+1)))
    (hClosure : closure (D.carrier : Set (Space (m+1)))⊆Dhat.carrier)
    (hExterior : (O : Set (Space (m+1)))=
      (Dhat.carrier : Set (Space (m+1))) \ closure (D.carrier : Set (Space (m+1))))
    (hp : 1<p) (hp2 : p<2)
    (γ : Space (m+1)→ℝ) (a : Space (m+1)→Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (bE : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ (O : Set (Space (m+1))))
    (Q : DerivLp (m+1) 2 (Dhat.carrier : Set (Space (m+1))) →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (Dhat.carrier : Set (Space (m+1))))
    (hGlobal : ∀ (F : DerivLp (m+1) 2 (Dhat.carrier : Set (Space (m+1))))
      (Φ : Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (Dhat.carrier : Set (Space (m+1)))),
      (∀ᵐ x ∂WeightedCalderon.WeakProblem.domainMeasure D.carrier,a x=0 →
        wkpGradientCLM Φ.val x=0) →
      Integrable (fun x => ⟪wkpGradientCLM Φ.val x,
        fluxDerivative p (γ x) (a x) (wkpGradientCLM Φ.val x)⟫_ℝ)
          (WeightedCalderon.WeakProblem.domainMeasure D.carrier) →
      (∫ x,∑ i,∑ j,bE i j x*(wkpGradientCLM (Q F).val x) j*
        (wkpGradientCLM Φ.val x) i
          ∂SobolevSpace.domainMeasure (m+1) (O : Set (Space (m+1))))+
      (∫ x,⟪wkpGradientCLM (Q F).val x,
        fluxDerivative p (γ x) (a x) (wkpGradientCLM Φ.val x)⟫_ℝ
          ∂WeightedCalderon.WeakProblem.domainMeasure D.carrier)=
      ∫ x,F x*wkpBaseCoordinateCLM Φ.val x
        ∂SobolevSpace.domainMeasure (m+1) (Dhat.carrier : Set (Space (m+1))))
    (T : Set (Space (m+1))) (hT : IsOpen T) (hTD : T⊆Dhat.carrier)
    (g : CalderonN.MetricField (m+1)) (hg : CalderonN.SmoothMetric T g)
    (hTR : T⊆WeightedCalderon.Accessibility.regularNeighborhood D.carrier a)
    (hMatchInterior : ∀ x∈(D.carrier : Set (Space (m+1)))∩T,∀ i j,
      CalderonN.divergenceCoeff g x i j=LinearizedLocal.coefficient p γ a i j x)
    (hMatchExterior : ∀ i j,∀ᵐ x ∂SobolevSpace.domainMeasure (m+1)
      (O : Set (Space (m+1))),x∈T → CalderonN.divergenceCoeff g x i j=bE i j x)
    (hSymQ : ∀ F H,⟪baseCoordCLM (Q F),H⟫_ℝ=⟪F,baseCoordCLM (Q H)⟫_ℝ)
    (x y : Space (m+1)) (hx : x∈T) (hy : y∈T) (hne : x≠y) :
    ∃ r : ActualSourceKernelRectangle Dhat Q T,x∈r.V ∧ y∈r.U := by
  let K : Set (Space (m+1)) := {x,y}
  have hK : IsCompact K := isCompact_singleton.insert x
  have hKT : K⊆T := by
    simp only [K,insert_subset_iff,singleton_subset_iff]
    exact ⟨hx,hy⟩

  obtain ⟨W,G,δ,hW,hKW,hWT,hG,hMatch,hδ,hBand⟩ :=
    exists_actual_regular_neighborhood_compact_metric_model
      D.carrier a T hT g hg K hK hKT (hKT.trans hTR)
  let C := CalderonN.divergenceCoeff G
  have hC : CalderonN.SmoothMetric univ C :=
    smoothMetric_divergenceCoeff_global G hG
  have hInterior : ∀ x∈(D.carrier : Set (Space (m+1)))∩W,∀ i j,
      C x i j=LinearizedLocal.coefficient p γ a i j x := by
    intro x hx i j
    have hVal : G x=g x := hMatch hx.2
    have h := hMatchInterior x ⟨hx.1,hWT hx.2⟩ i j
    simpa only [C,CalderonN.divergenceCoeff,CalderonN.chartVolume,hVal] using! h
  have hExteriorModel : ∀ i j,∀ᵐ x ∂SobolevSpace.domainMeasure (m+1)
      (O : Set (Space (m+1))),x∈W → C x i j=bE i j x := by
    intro i j
    filter_upwards [hMatchExterior i j] with x hx hxW
    have hVal : G x=g x := hMatch hxW
    have h := hx (hWT hxW)
    simpa only [C,CalderonN.divergenceCoeff,CalderonN.chartVolume,hVal] using! h
  obtain ⟨α,hA,hLocal⟩ :=
    exists_actual_singular_full_source_residual_on_regular_room
      D Dhat O hClosure hExterior hp hp2 γ a hγ ha bE Q hGlobal
        W (hWT.trans hTD) δ hδ hBand C hC hInterior hExteriorModel
  let A := w1MatrixBase (globalSmoothTensorGraph Dhat C hC 1)
  have hSymR :
      ∀ F H,⟪baseCoordCLM
        (matchedPhysicalSourceResidual (Nat.succ_pos m) Dhat.bounded A hA Q F),H⟫_ℝ=
        ⟪F,baseCoordCLM
          (matchedPhysicalSourceResidual (Nat.succ_pos m) Dhat.bounded A hA Q H)⟫_ℝ :=
    matchedPhysicalSourceResidual_selfadjoint (Nat.succ_pos m) Dhat.bounded A hA
      (smoothTensor_native_matrix_symmetric Dhat C hC) Q hSymQ
  obtain ⟨r,hxV,hyU⟩ := exists_actual_matched_source_kernel_rectangle_at
    Dhat C hC hA Q W hW (hWT.trans hTD) hSymR hLocal
      x y (hKW (by simp [K])) (hKW (by simp [K])) hne
  let rT : ActualSourceKernelRectangle Dhat Q T :=
    { U := r.U,V := r.V,compactU := r.compactU,compactV := r.compactV,
      closureU := r.closureU.trans hWT,closureV := r.closureV.trans hWT,
      insideU := r.insideU,insideV := r.insideV,separated := r.separated,
      kernel := r.kernel,smooth := r.smooth,compactKernel := r.compactKernel,
      symmetric := r.symmetric,sourceLp := r.sourceLp,reverseLp := r.reverseLp,
      forward := r.forward,reverse := r.reverse }
  exact ⟨rT,hxV,hyU⟩

end WeightedCalderon.PhysicalExterior
