module
public import GreenDiagonalIntegrability
public import ActualMatchedWindowJointIntegrability
public import ActualSingularFullSourceRegularResidual
public import ActualSingularAccessibleRoomKernelRectangles
public import ActualPatchedKernelMatchedWindow
public import CompactLocalGreenGermAssembly
public import ActualRegularNeighborhoodMetricModel
public import MetricConductivitySmooth
public import ActualCompactMatchedMetricGreenPotential
public import ActualKernelCompactPotentialCoherence
public import MatchedPhysicalCollarResidual
public import MatrixSameCutoffSymmetry

/-! SAME enlarged singular source on ACTUAL regular neighborhoods, with
no ambient nonzero field premise. Every exterior point can be retained.
Compact regular-band and smooth-metric construction replace the auxiliary
ambient vector model; the accepted genuine fixed-Q/joint-L1 proof is reused.
New generalization by Codex AI.

SAME arbitrary enlarged singular source, including diagonal joint L1.
New joint-L1 exposure: Codex AI. The constructed
compact windows below and their true local full-product integrability supply
the diagonal models; no joint-integrability certificate is assumed.
The accepted parent proof is reused in full with its original attribution.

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
open WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory TopologicalSpace
open scoped ENNReal Sobolev InnerProductSpace Distributions ContDiff
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (0 < m+1)]

theorem exists_actual_singular_accessible_room_source_greenGerm_with_potentials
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
    (hn : 3 ≤ m+1)
    (hΓT : frontier (D.carrier : Set (Space (m+1)))⊆T) :
    ∃ cover : ∀ q∈WeightedCalderon.SuperquadraticSource.regularOffDiagonal T,
        ∃ r : ActualSourceKernelRectangle Dhat Q T,q.1∈r.V ∧ q.2∈r.U,
      let H := actualPatchedSourceKernel Dhat Q T cover
      CalderonN.GreenGerm T g H ∧ LocallyIntegrableOn H (T ×ˢ T) volume ∧ Measurable H ∧
      (∀ x y,H (x,y)=H (y,x)) ∧
      (∀ q,q∉WeightedCalderon.SuperquadraticSource.regularOffDiagonal T → H q=0) ∧
      ∀ (K : Set (Space (m+1))),IsCompact K → K⊆T →
        ∃ N : Opens (Space (m+1)),K⊆N ∧ (N : Set (Space (m+1)))⊆T ∧
          (∀ f : SmoothTest Dhat.carrier,tsupport (f : Space (m+1)→ℝ)⊆N →
          ∃ v : Space (m+1)→ℝ,ContDiffOn ℝ ∞ v (N : Set (Space (m+1))) ∧
            v=ᵐ[SobolevSpace.domainMeasure (m+1) (N : Set (Space (m+1)))]
              (baseCoordCLM (Q (nativeCompactTestSource
                (Dhat.carrier : Set (Space (m+1))) (globalizeNativeTest f))) : Space (m+1)→ℝ) ∧
            ∀ x∈N,Integrable (fun y => H (x,y)*f y)
              (SobolevSpace.domainMeasure (m+1) (Dhat.carrier : Set (Space (m+1)))) ∧
              (∫ y,H (x,y)*f y
                ∂SobolevSpace.domainMeasure (m+1) (Dhat.carrier : Set (Space (m+1))))=v x) := by
  letI : NeZero (m+1) := ⟨Nat.succ_ne_zero m⟩
  have hLocalCover (N : Opens (Space (m+1))) (hNT : (N : Set (Space (m+1)))⊆T)
      (q : Space (m+1)×Space (m+1)) (hq : q∈CalderonN.OffDiagonal (N : Set (Space (m+1)))) :
      ∃ r : ActualSourceKernelRectangle Dhat Q T,
        q.1∈r.V ∧ q.2∈r.U ∧ r.V≤N ∧ r.U≤N := by
    have hgN : CalderonN.SmoothMetric (N : Set (Space (m+1))) g :=
      ⟨fun i j => (hg.1 i j).mono hNT,fun x hx => hg.2 x (hNT hx)⟩
    have hExtN : ∀ i j,∀ᵐ x ∂SobolevSpace.domainMeasure (m+1)
        (O : Set (Space (m+1))),x∈N → CalderonN.divergenceCoeff g x i j=bE i j x :=
      fun i j => (hMatchExterior i j).mono (fun x hx hxN => hx (hNT hxN))
    obtain ⟨r,hx,hy⟩ := exists_actual_singular_accessible_room_kernel_rectangle
      D Dhat O hClosure hExterior hp hp2 γ a hγ ha bE Q hGlobal
        N N.isOpen (hNT.trans hTD) g hgN (fun x hx => hTR (hNT hx))
        (fun x hx => hMatchInterior x ⟨hx.1,hNT hx.2⟩)
        hExtN hSymQ q.1 q.2 hq.1 hq.2.1 hq.2.2
    let rT : ActualSourceKernelRectangle Dhat Q T :=
      { U := r.U,V := r.V,compactU := r.compactU,compactV := r.compactV,
        closureU := r.closureU.trans hNT,closureV := r.closureV.trans hNT,
        insideU := r.insideU,insideV := r.insideV,separated := r.separated,
        kernel := r.kernel,smooth := r.smooth,compactKernel := r.compactKernel,
        symmetric := r.symmetric,sourceLp := r.sourceLp,reverseLp := r.reverseLp,
        forward := r.forward,reverse := r.reverse }
    exact ⟨rT,hx,hy,subset_closure.trans r.closureV,subset_closure.trans r.closureU⟩
  have cover : ∀ q∈WeightedCalderon.SuperquadraticSource.regularOffDiagonal T,
      ∃ r : ActualSourceKernelRectangle Dhat Q T,q.1∈r.V ∧ q.2∈r.U := by
    intro q hq
    obtain ⟨r,hx,hy,_hVN,_hUN⟩ :=
      hLocalCover (⟨T,hT⟩ : Opens (Space (m+1))) (subset_refl _) q hq
    exact ⟨r,hx,hy⟩
  let H := actualPatchedSourceKernel Dhat Q T cover
  have hSmooth : ContDiffOn ℝ ∞ H (CalderonN.OffDiagonal T) :=
    actualPatchedSourceKernel_contDiffOn Dhat Q T cover
  have hSym : ∀ z∈CalderonN.OffDiagonal T,H z=H (z.2,z.1) := by
    intro z _hz
    exact actualPatchedSourceKernel_symmetric Dhat Q T cover z.1 z.2
  have hCompact : ∀ (K : Set (Space (m+1))),IsCompact K → K⊆T →
      ∃ (N : Opens (Space (m+1))) (Hloc : Space (m+1)×Space (m+1)→ℝ),
        K⊆N ∧ (N : Set (Space (m+1)))⊆T ∧
        CalderonN.GreenGerm (N : Set (Space (m+1))) g Hloc ∧
        LocallyIntegrableOn Hloc ((N : Set (Space (m+1))) ×ˢ (N : Set (Space (m+1)))) volume ∧
        EqOn H Hloc (CalderonN.OffDiagonal (N : Set (Space (m+1)))) ∧
        (∀ f : SmoothTest Dhat.carrier,tsupport (f : Space (m+1)→ℝ)⊆N →
          ∃ v : Space (m+1)→ℝ,ContDiffOn ℝ ∞ v (N : Set (Space (m+1))) ∧
            v=ᵐ[SobolevSpace.domainMeasure (m+1) (N : Set (Space (m+1)))]
              (baseCoordCLM (Q (nativeCompactTestSource
                (Dhat.carrier : Set (Space (m+1))) (globalizeNativeTest f))) : Space (m+1)→ℝ) ∧
            ∀ x∈N,Integrable (fun y => H (x,y)*f y)
              (SobolevSpace.domainMeasure (m+1) (Dhat.carrier : Set (Space (m+1)))) ∧
              (∫ y,H (x,y)*f y
                ∂SobolevSpace.domainMeasure (m+1) (Dhat.carrier : Set (Space (m+1))))=v x) := by
    intro K hK hKT
    let K0 := frontier (D.carrier : Set (Space (m+1)))∪K
    have hΓ : IsCompact (frontier (D.carrier : Set (Space (m+1)))) :=
      Metric.isCompact_of_isClosed_isBounded isClosed_frontier
        (D.bounded.closure.subset frontier_subset_closure)
    have hK0 : IsCompact K0 := hΓ.union hK
    have hK0T : K0⊆T := union_subset hΓT hKT
    obtain ⟨W,G,δ,hW,hKW,hWT,hG,hMatch,hδ,hBand⟩ :=
      exists_actual_regular_neighborhood_compact_metric_model
        D.carrier a T hT g hg K0 hK0 hK0T (hK0T.trans hTR)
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
        ∀ F J,⟪baseCoordCLM
          (matchedPhysicalSourceResidual (Nat.succ_pos m) Dhat.bounded A hA Q F),J⟫_ℝ=
          ⟪F,baseCoordCLM
            (matchedPhysicalSourceResidual (Nat.succ_pos m) Dhat.bounded A hA Q J)⟫_ℝ :=
      matchedPhysicalSourceResidual_selfadjoint (Nat.succ_pos m) Dhat.bounded A hA
        (smoothTensor_native_matrix_symmetric Dhat C hC) Q hSymQ
    obtain ⟨w,hK0N,hGreen,hPotential⟩ := exists_actual_compact_matched_metric_greenGerm_with_potentials
      hn D Dhat K0 hK0 (hK0T.trans hTD) subset_union_left
        G hG hA Q W hW hKW (hWT.trans hTD) hSymR hLocal
    have hGN : CalderonN.SmoothMetric (w.room : Set (Space (m+1))) G :=
      ⟨fun i j => (hG.1 i j).mono (subset_univ _),
        fun x _hx => hG.2 x (mem_univ x)⟩
    have hGreenT : CalderonN.GreenGerm (w.room : Set (Space (m+1))) g
        (actualMatchedKernelFunction Dhat C hC hA w.residual) :=
      CalderonN.GreenGerm.restrict_congr_metric w.room.isOpen w.room.isOpen
        (subset_refl _) hGN (hMatch.mono w.room_inside) hGreen
    have hEq := actualPatchedSourceKernel_eq_matched_window
      D Dhat Q T cover hLocalCover C hC hA W w (w.room_inside.trans hWT)
    exact ⟨w.room,actualMatchedKernelFunction Dhat C hC hA w.residual,
      subset_union_right.trans hK0N,w.room_inside.trans hWT,hGreenT,
      w.joint_locallyIntegrable,hEq,
      actual_kernel_compact_point_potential_transfer Dhat (w.room : Set (Space (m+1)))
        H (actualMatchedKernelFunction Dhat C hC hA w.residual) hEq Q hPotential⟩
  have hCompactG : ∀ (K : Set (Space (m+1))), IsCompact K → K⊆T →
      ∃ (N : Opens (Space (m+1))) (Hloc : Space (m+1)×Space (m+1)→ℝ),
        K⊆N ∧ (N : Set (Space (m+1)))⊆T ∧
        CalderonN.GreenGerm (N : Set (Space (m+1))) g Hloc ∧
        EqOn H Hloc (CalderonN.OffDiagonal (N : Set (Space (m+1)))) := by
    intro K hK hKT
    obtain ⟨N,Hloc,hKN,hNT,hGerm,_hJoint,hEq,_hPotential⟩ := hCompact K hK hKT
    exact ⟨N,Hloc,hKN,hNT,hGerm,hEq⟩
  have hJoint : LocallyIntegrableOn H (T ×ˢ T) volume := by
    letI : NeZero (m+1) := ⟨Nat.succ_ne_zero m⟩
    apply kernel_locallyIntegrable_joint_of_diagonal_models T hT H hSmooth
    intro x hx
    obtain ⟨N,Hloc,hKN,hNT,_hGerm,hLocal,hEq,_hPotential⟩ :=
      hCompact {x} (isCompact_singleton) (singleton_subset_iff.mpr hx)
    refine ⟨N,N.isOpen,hKN (mem_singleton x),hNT,Hloc,fun _ => 0,
      hLocal,continuousOn_const,?_⟩
    intro a ha b hb hab
    rw [hEq ⟨ha,hb,hab⟩,sub_self]
  refine ⟨cover,?_⟩
  dsimp only
  refine ⟨actual_greenGerm_of_compact_local_germs T hT g hg H hSmooth hSym hCompactG,
    hJoint,
    actualPatchedSourceKernel_measurable Dhat Q T cover hT,
    actualPatchedSourceKernel_symmetric Dhat Q T cover,
    actualPatchedSourceKernel_zero_outside Dhat Q T cover,?_⟩
  intro K hK hKT
  obtain ⟨N,Hloc,hKN,hNT,_hGerm,_hJoint,_hEq,hPotential⟩ := hCompact K hK hKT
  exact ⟨N,hKN,hNT,hPotential⟩

end WeightedCalderon.PhysicalExterior
