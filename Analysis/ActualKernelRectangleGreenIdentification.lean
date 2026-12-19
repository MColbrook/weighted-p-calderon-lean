module
public import ActualKernelRectangleTensorAction
public import ActualKernelTensorUniqueness
/-! Actual fixed-Q rectangle kernels coincide with any selected Green
distribution having the genuine SAME-Q compact tensor readings. The
distribution's true off-diagonal function reading is derived from its
full product integral reading. Native LF tensor density, actual support
inclusions and continuity then identify every point of the rectangle.
Codex AI; attributed actual rectangle source
readouts, native tensor density and function-distribution injectivity reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open Set Filter MeasureTheory TopologicalSpace CalderonN
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.GreenSource WeightedCalderon.WeakProblem
open WeightedCalderon.DistributionRegularity
open scoped ENNReal Sobolev ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

theorem actual_source_kernel_rectangle_eq_selected_green
    (D : SmoothBoundedDomain (m+1))
    (Q : DerivLp (m+1) 2 (D.carrier : Set (X (m+1))) →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (X (m+1))))
    (R : Set (X (m+1))) (r : ActualSourceKernelRectangle D Q R)
    (N : Opens (X (m+1))) (hND : N≤D.carrier)
    (hVN : r.V≤N) (hUN : r.U≤N)
    (T : 𝓓'(nativeProductDomain N N,ℝ)) (H : X (m+1)×X (m+1)→ℝ)
    (hH : ContDiffOn ℝ ∞ H (OffDiagonal (N : Set (X (m+1)))))
    (hRep : ∀ Ψ : 𝓓(nativeProductDomain N N,ℝ),
      T Ψ=∫ z,Ψ z*H z
        ∂(SobolevSpace.domainMeasure (m+1) (D.carrier : Set (X (m+1)))).prod
          (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (X (m+1)))))
    (hTensor : ∀ φ f : SmoothTest N,
      T (nativeTensorTest N N φ f)=
        ⟪compactTestSource D.carrier D.bounded
            ((TestFunction.monoCLM ℝ : 𝓓(N,ℝ) →L[ℝ] 𝓓(D.carrier,ℝ)) φ),
          baseCoordCLM (Q (compactTestSource D.carrier D.bounded
            ((TestFunction.monoCLM ℝ : 𝓓(N,ℝ) →L[ℝ] 𝓓(D.carrier,ℝ)) f)))⟫_ℝ) :
    EqOn r.kernel H ((r.V : Set (X (m+1)))×ˢ(r.U : Set (X (m+1)))) := by
  letI : NeZero (m+1) := ⟨Nat.succ_ne_zero m⟩
  let O := nativeProductDomain r.V r.U
  let B := nativeOffDiagonalDomain N
  have hOB : O≤B := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    refine ⟨hVN hx,hUN hy,?_⟩
    intro he
    exact Set.disjoint_left.mp r.separated (subset_closure hy)
      (he ▸ subset_closure hx)
  have hBN : B≤nativeProductDomain N N := fun z hz => ⟨hz.1,hz.2.1⟩
  have hliB : LocallyIntegrableOn H (B : Set (X (m+1)×X (m+1)))
      (volume.restrict (B : Set (X (m+1)×X (m+1)))) :=
    hH.continuousOn.locallyIntegrableOn B.isOpen.measurableSet
  have hliH : LocallyIntegrableOn H (O : Set (X (m+1)×X (m+1)))
      (volume.restrict (O : Set (X (m+1)×X (m+1)))) :=
    (hH.continuousOn.mono hOB).locallyIntegrableOn O.isOpen.measurableSet
  have hliR : LocallyIntegrableOn r.kernel (O : Set (X (m+1)×X (m+1)))
      (volume.restrict (O : Set (X (m+1)×X (m+1)))) :=
    r.smooth.continuous.continuousOn.locallyIntegrableOn O.isOpen.measurableSet
  let TH := Distribution.ofFun O H
    (volume.restrict (O : Set (X (m+1)×X (m+1)))) ⊤
  let TR := Distribution.ofFun O r.kernel
    (volume.restrict (O : Set (X (m+1)×X (m+1)))) ⊤
  have hOff := actual_product_kernel_offDiagonal_reading D N hND T H hH hRep
  have hRestr :
      (Distribution.ofFun B H
        (volume.restrict (B : Set (X (m+1)×X (m+1)))) ⊤).comp
        (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(B,ℝ))=TH := by
    ext Ψ
    change Distribution.ofFun B H
        (volume.restrict (B : Set (X (m+1)×X (m+1)))) ⊤
        ((TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(B,ℝ)) Ψ)=
      Distribution.ofFun O H
        (volume.restrict (O : Set (X (m+1)×X (m+1)))) ⊤ Ψ
    rw [Distribution.ofFun_apply hliB,Distribution.ofFun_apply hliH]
    simp_rw [native_test_inclusion_apply hOB]
    have hz : ∀ z,z∉(O : Set (X (m+1)×X (m+1))) → Ψ z*H z=0 := by
      intro z hz
      rw [image_eq_zero_of_notMem_tsupport (fun ht => hz (Ψ.tsupport_subset ht)),zero_mul]
    have hi := setIntegral_eq_integral_of_forall_compl_eq_zero
      (μ := volume.restrict (B : Set (X (m+1)×X (m+1)))) hz
    simpa only [smul_eq_mul,Measure.restrict_restrict O.isOpen.measurableSet,
      inter_eq_left.mpr hOB] using hi.symm
  have hAction (Ψ : 𝓓(O,ℝ)) :
      T ((TestFunction.monoCLM ℝ :
          𝓓(B,ℝ) →L[ℝ] 𝓓(nativeProductDomain N N,ℝ))
        ((TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(B,ℝ)) Ψ))=TH Ψ := by
    have ha := congrArg (fun S : 𝓓'(B,ℝ) =>
      S ((TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(B,ℝ)) Ψ)) hOff
    have hb := congrArg (fun S : 𝓓'(O,ℝ) => S Ψ) hRestr
    exact ha.trans hb
  have hDist : TR=TH := by
    apply native_distribution_eq_of_tensor_tests r.V r.U TR TH
    intro φ f
    let φN : SmoothTest N :=
      { toFun := φ.toFun
        contDiff' := φ.contDiff
        hasCompactSupport' := φ.hasCompactSupport
        tsupport_subset' := φ.tsupport_subset.trans hVN }
    let fN : SmoothTest N :=
      { toFun := f.toFun
        contDiff' := f.contDiff
        hasCompactSupport' := f.hasCompactSupport
        tsupport_subset' := f.tsupport_subset.trans hUN }
    have hInc :
        (TestFunction.monoCLM ℝ :
            𝓓(B,ℝ) →L[ℝ] 𝓓(nativeProductDomain N N,ℝ))
          ((TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(B,ℝ))
            (nativeTensorTest r.V r.U φ f))=
        nativeTensorTest N N φN fN := by
      ext z
      rw [native_test_inclusion_apply hBN,native_test_inclusion_apply hOB]
      rfl
    have hObservation :
        compactTestSource D.carrier D.bounded
          ((TestFunction.monoCLM ℝ : 𝓓(N,ℝ) →L[ℝ] 𝓓(D.carrier,ℝ)) φN)=
        compactTestSource D.carrier D.bounded
          ((TestFunction.monoCLM ℝ : 𝓓(r.V,ℝ) →L[ℝ] 𝓓(D.carrier,ℝ)) φ) := by
      apply Lp.ext
      filter_upwards [
        compactTestSource_ae D.carrier D.bounded
          ((TestFunction.monoCLM ℝ : 𝓓(N,ℝ) →L[ℝ] 𝓓(D.carrier,ℝ)) φN),
        compactTestSource_ae D.carrier D.bounded
          ((TestFunction.monoCLM ℝ : 𝓓(r.V,ℝ) →L[ℝ] 𝓓(D.carrier,ℝ)) φ)] with z hz₁ hz₂
      rw [hz₁,hz₂,native_test_inclusion_apply hND,native_test_inclusion_apply r.insideV]
      rfl
    have hSource :
        compactTestSource D.carrier D.bounded
          ((TestFunction.monoCLM ℝ : 𝓓(N,ℝ) →L[ℝ] 𝓓(D.carrier,ℝ)) fN)=
        compactTestSource D.carrier D.bounded
          ((TestFunction.monoCLM ℝ : 𝓓(r.U,ℝ) →L[ℝ] 𝓓(D.carrier,ℝ)) f) := by
      apply Lp.ext
      filter_upwards [
        compactTestSource_ae D.carrier D.bounded
          ((TestFunction.monoCLM ℝ : 𝓓(N,ℝ) →L[ℝ] 𝓓(D.carrier,ℝ)) fN),
        compactTestSource_ae D.carrier D.bounded
          ((TestFunction.monoCLM ℝ : 𝓓(r.U,ℝ) →L[ℝ] 𝓓(D.carrier,ℝ)) f)] with z hz₁ hz₂
      rw [hz₁,hz₂,native_test_inclusion_apply hND,native_test_inclusion_apply r.insideU]
      rfl
    calc
      _ = ⟪compactTestSource D.carrier D.bounded
          ((TestFunction.monoCLM ℝ : 𝓓(r.V,ℝ) →L[ℝ] 𝓓(D.carrier,ℝ)) φ),
          baseCoordCLM (Q (compactTestSource D.carrier D.bounded
            ((TestFunction.monoCLM ℝ : 𝓓(r.U,ℝ) →L[ℝ] 𝓓(D.carrier,ℝ)) f)))⟫_ℝ :=
        actual_source_kernel_rectangle_tensor_action D Q R r φ f
      _ = T (nativeTensorTest N N φN fN) := by
        rw [hTensor,hObservation,hSource]
      _ = T ((TestFunction.monoCLM ℝ :
          𝓓(B,ℝ) →L[ℝ] 𝓓(nativeProductDomain N N,ℝ))
        ((TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(B,ℝ))
          (nativeTensorTest r.V r.U φ f))) := congrArg T hInc.symm
      _ = _ := hAction _
  have hAEraw := Distribution.ofFun_injective hliR hliH hDist
  have hAE : r.kernel=ᵐ[volume.restrict (O : Set (X (m+1)×X (m+1)))] H := by
    simpa only [Measure.restrict_restrict O.isOpen.measurableSet,inter_self] using hAEraw
  exact Measure.eqOn_open_of_ae_eq hAE O.isOpen r.smooth.continuous.continuousOn
    (hH.continuousOn.mono hOB)

end WeightedCalderon.PhysicalExterior
