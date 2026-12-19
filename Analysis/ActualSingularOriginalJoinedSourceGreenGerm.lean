module
public import ActualSingularRegularRoomGreenGerm
public import ActualOriginalJoinedRegularMetricRoom
public import ActualCompactMatchedKernelWindow
public import ActualMatchedCompactGreen
public import ActualCompactPositiveMetricModel
public import MetricConductivitySmooth
public import MatchedPhysicalCollarResidual
public import MatrixSameCutoffSymmetry

/-! SAME arbitrary enlarged singular source: its literal FULL global constrained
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

theorem exists_actual_singular_original_joined_source_greenGerm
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
    (hn : 3 ≤ m+1) (F0 : Space (m+1)→ℝ) (hF0 : ContDiff ℝ 1 F0)
    (hu : IsWeakSolution D.carrier p γ F0 (gradient F0))
    (hRelative : ContDiffOn ℝ ∞ F0
      (closure (D.carrier : Set (Space (m+1)))∩{x | gradient F0 x≠0}))
    (hField : EqOn a (gradient F0) (closure (D.carrier : Set (Space (m+1)))))
    (hBoundaryNon : ∀ x∈frontier (D.carrier : Set (Space (m+1))),gradient F0 x≠0)
    (seed : Space (m+1)) (hSeed : seed∈D.carrier) (hNonSeed : gradient F0 seed≠0)
    (g : CalderonN.MetricField (m+1)) (hg : CalderonN.SmoothMetric univ g)
    {α0 : ℝ} (hA0 : AEUniformlyElliptic
      (w1MatrixBase (globalSmoothTensorGraph Dhat (CalderonN.divergenceCoeff g)
        (smoothMetric_divergenceCoeff_global g hg) 1)) α0)
    (V0 : Set (Space (m+1)))
    (w0 : ActualMatchedKernelWindow D Dhat (CalderonN.divergenceCoeff g)
      (smoothMetric_divergenceCoeff_global g hg) hA0 Q V0)
    (hInterior : ∀ x∈(D.carrier : Set (Space (m+1)))∩w0.room,∀ i j,
      CalderonN.divergenceCoeff g x i j=LinearizedLocal.coefficient p γ a i j x)
    (hExteriorCoeff : ∀ i j,∀ᵐ x ∂SobolevSpace.domainMeasure (m+1)
      (O : Set (Space (m+1))),x∈w0.room →
        CalderonN.divergenceCoeff g x i j=bE i j x)
    (hSymQ : ∀ F H,⟪baseCoordCLM (Q F),H⟫_ℝ=⟪F,baseCoordCLM (Q H)⟫_ℝ) :
    let C := connectedComponentIn
      ((D.carrier : Set (Space (m+1)))∩{x | gradient F0 x≠0}) seed
    ∃ (T : Set (Space (m+1))) (gT : CalderonN.MetricField (m+1)),
      IsOpen T ∧ frontier (D.carrier : Set (Space (m+1)))⊆T ∧ C⊆T ∧
      T⊆Dhat.carrier ∧ CalderonN.SmoothMetric T gT ∧
      EqOn gT (linearizedMetric p γ (gradient F0)) C ∧ EqOn gT g w0.room ∧
      ∃ cover : ∀ q∈WeightedCalderon.SuperquadraticSource.regularOffDiagonal T,
          ∃ r : ActualSourceKernelRectangle Dhat Q T,q.1∈r.V ∧ q.2∈r.U,
        let H := actualPatchedSourceKernel Dhat Q T cover
        CalderonN.GreenGerm T gT H ∧ Measurable H ∧
        (∀ x y,H (x,y)=H (y,x)) ∧
        (∀ q,q∉WeightedCalderon.SuperquadraticSource.regularOffDiagonal T → H q=0) ∧
        EqOn H (actualMatchedKernelFunction Dhat (CalderonN.divergenceCoeff g)
          (smoothMetric_divergenceCoeff_global g hg) hA0 w0.residual)
          (CalderonN.OffDiagonal (T∩w0.room)) := by
  dsimp only
  let C := connectedComponentIn
    ((D.carrier : Set (Space (m+1)))∩{x | gradient F0 x≠0}) seed
  have hCD : C⊆(D.carrier : Set (Space (m+1))) :=
    (connectedComponentIn_subset _ seed).trans inter_subset_left
  have hOriginalMatch : ∀ x∈(D.carrier : Set (Space (m+1)))∩w0.room,∀ i j,
      CalderonN.divergenceCoeff g x i j=
        LinearizedLocal.coefficient p γ (gradient F0) i j x := by
    intro x hx i j
    have h := hInterior x hx i j
    have hv : a x=gradient F0 x := hField (subset_closure hx.1)
    simpa only [LinearizedLocal.coefficient,hv] using! h
  obtain ⟨T,gT,hDef,hT,hΓT,hCT,hUnion,hNon,hgT,hgTN,hgTC,hTensor⟩ :=
    WeightedCalderon.CriticalRegularity.exists_actual_original_joined_regular_metric_room
      D hn hp γ F0 hγ hF0 hu hRelative seed hSeed hNonSeed
        w0.room w0.room.isOpen w0.frontier_inside hBoundaryNon g hg hOriginalMatch
  have hTD : T⊆Dhat.carrier := by
    intro x hx
    rcases hUnion hx with hxN|hxC
    · exact w0.inside hxN
    · exact hClosure (subset_closure (hCD hxC))
  have hTensorA : ∀ x∈(D.carrier : Set (Space (m+1)))∩T,∀ i j,
      CalderonN.divergenceCoeff gT x i j=LinearizedLocal.coefficient p γ a i j x := by
    intro x hx i j
    have h := hTensor x hx i j
    have hv : gradient F0 x=a x := (hField (subset_closure hx.1)).symm
    simpa only [LinearizedLocal.coefficient,hv] using! h
  have hExtT : ∀ i j,∀ᵐ x ∂SobolevSpace.domainMeasure (m+1)
      (O : Set (Space (m+1))),x∈T →
        CalderonN.divergenceCoeff gT x i j=bE i j x := by
    intro i j
    filter_upwards [ae_restrict_mem O.isOpen.measurableSet,hExteriorCoeff i j]
      with x hxO hx hxT
    have hxN : x∈w0.room := by
      rcases hUnion hxT with hxN|hxC
      · exact hxN
      · have hxExt : x∈(Dhat.carrier : Set (Space (m+1)))\
            closure (D.carrier : Set (Space (m+1))) := by
          simpa only [hExterior] using hxO
        exact False.elim (hxExt.2 (subset_closure (hCD hxC)))
    have hVal : gT x=g x := hgTN hxN
    have he := hx hxN
    simpa only [CalderonN.divergenceCoeff,CalderonN.chartVolume,hVal] using! he
  obtain ⟨cover,hGreen,hMeas,hSym,hZero⟩ :=
    exists_actual_singular_regular_room_source_greenGerm
      D Dhat O hClosure hExterior hp hp2 γ a hγ ha bE Q hGlobal
        T hT hTD gT hgT (gradient F0)
        (WeightedCalderon.CriticalRegularity.actual_gradient_continuous_of_C1 F0 hF0)
        hNon (fun x hx => hField (subset_closure hx.1)) hTensorA hExtT hSymQ hn hΓT
  let H := actualPatchedSourceKernel Dhat Q T cover
  refine ⟨T,gT,hT,hΓT,hCT,hTD,hgT,hgTC,hgTN,cover,hGreen,hMeas,hSym,hZero,?_⟩
  intro q hq
  let N : Opens (Space (m+1)) := ⟨T∩w0.room,hT.inter w0.room.isOpen⟩
  have hgN : CalderonN.SmoothMetric (N : Set (Space (m+1))) gT :=
    ⟨fun i j => (hgT.1 i j).mono inter_subset_left,
      fun x hx => hgT.2 x hx.1⟩
  have hEN : ∀ i j,∀ᵐ x ∂SobolevSpace.domainMeasure (m+1)
      (O : Set (Space (m+1))),x∈N →
        CalderonN.divergenceCoeff gT x i j=bE i j x :=
    fun i j => (hExtT i j).mono (fun x hx hxN => hx hxN.1)
  obtain ⟨r,hx,hy⟩ := exists_actual_singular_regular_room_kernel_rectangle
    D Dhat O hClosure hExterior hp hp2 γ a hγ ha bE Q hGlobal
      N N.isOpen (inter_subset_left.trans hTD) gT hgN (gradient F0)
      (WeightedCalderon.CriticalRegularity.actual_gradient_continuous_of_C1 F0 hF0)
      (fun x hx => hNon x hx.1)
      (fun x hx => hField (subset_closure hx.1))
      (fun x hx => hTensorA x ⟨hx.1,hx.2.1⟩)
      hEN hSymQ q.1 q.2 hq.1 hq.2.1 hq.2.2
  let rT : ActualSourceKernelRectangle Dhat Q T :=
    { U := r.U,V := r.V,compactU := r.compactU,compactV := r.compactV,
      closureU := r.closureU.trans inter_subset_left,
      closureV := r.closureV.trans inter_subset_left,
      insideU := r.insideU,insideV := r.insideV,separated := r.separated,
      kernel := r.kernel,smooth := r.smooth,compactKernel := r.compactKernel,
      symmetric := r.symmetric,sourceLp := r.sourceLp,reverseLp := r.reverseLp,
      forward := r.forward,reverse := r.reverse }
  have hVN : rT.V≤w0.room :=
    (subset_closure.trans r.closureV).trans inter_subset_right
  have hUN : rT.U≤w0.room :=
    (subset_closure.trans r.closureU).trans inter_subset_right
  have hEq := actual_source_kernel_rectangle_eq_selected_green
    Dhat Q T rT w0.room w0.inside hVN hUN
      (matchedSourceKernelDistribution Dhat (CalderonN.divergenceCoeff g)
        (smoothMetric_divergenceCoeff_global g hg) hA0 w0.residual w0.room)
      (actualMatchedKernelFunction Dhat (CalderonN.divergenceCoeff g)
        (smoothMetric_divergenceCoeff_global g hg) hA0 w0.residual)
      w0.regular (fun Ψ => (w0.function_action Ψ).2) w0.tensor_source
  exact (actualPatchedSourceKernel_eq_on_rectangle Dhat Q T cover rT ⟨hx,hy⟩).trans
    (hEq ⟨hx,hy⟩)

end WeightedCalderon.PhysicalExterior
