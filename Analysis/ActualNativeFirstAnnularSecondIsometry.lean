module
public import NativeFirstPairedHarmonicKernelCharts
public import PairedPhysicalChartAnnularContinuation
public import ActualPhysicalChartTransitionIsometry
/-! A genuine first native Green distribution and the actual harmonic/annular
second kernel construct a physical local isometry. All poles, coordinate maps,
Hessian frame and signed metric continuation are derived. This permits the
second kernel to be a genuinely transported physical one, without a supplied
transformed distribution. Codex AI; attributed native
pole range, paired charts, annular continuation and physical metric chain
rule proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open Set Filter MeasureTheory TopologicalSpace CalderonN Metric
open WeightedCalderon.GreenSource WeightedCalderon.WeakProblem
open WeightedCalderon.DistributionRegularity
open scoped ENNReal ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "Y" => X (m+1)

theorem exists_actual_isometry_from_native_first_annular_second
    (hn : 3 ≤ m+1) (D0 D : SmoothBoundedDomain (m+1)) (O S : Opens Y)
    (hExterior : (O : Set Y)=(D.carrier : Set Y)\closure (D0.carrier : Set Y))
    (hFront : frontier (O : Set Y)=frontier (D0.carrier : Set Y)∪frontier (D.carrier : Set Y))
    (hSD : (S : Set Y)⊆D.carrier) (hConn : IsConnected (S : Set Y))
    (g₁ g₂ : MetricField (m+1))
    (hg₁ : SmoothMetric (S : Set Y) g₁) (hg₂ : SmoothMetric (S : Set Y) g₂)
    (T₁ : 𝓓'(nativeProductDomain S S,ℝ))
    (hT₁ : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      T₁ (nativeFirstVariableMetricNegativeTestCLM (Nat.succ_pos m) S S g₁ hg₁ Ψ)=
        ∫ x,Ψ (x,x)*chartVolume g₁ x ∂volume.restrict (S : Set Y))
    (hSym₁ : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      T₁ Ψ=T₁ (nativeProductTestSwap S S Ψ))
    (H₁ H₂ : Y×Y→ℝ)
    (hH₁ : ContDiffOn ℝ ∞ H₁ (OffDiagonal (S : Set Y)))
    (hOff₁ : T₁.comp (TestFunction.monoCLM ℝ :
        𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ))=
      Distribution.ofFun (nativeOffDiagonalDomain S)
        (fun z => chartVolume g₁ z.1*H₁ z*chartVolume g₁ z.2)
        (volume.restrict (nativeOffDiagonalDomain S : Set (Y×Y))) ⊤)
    (hHK₂ : OffDiagonalHarmonicKernel (S : Set Y) g₂ H₂)
    (hAnn₂ : AnnularGreenGerm (S : Set Y) g₂ H₂)
    (hMetric : EqOn g₁ g₂ ((O : Set Y)∩(S : Set Y)))
    (hGreen : EqOn H₁ H₂ (OffDiagonal ((O : Set Y)∩(S : Set Y))))
    (P : Y) (hP : P∈frontier (D0.carrier : Set Y)) (hPS : P∈(S : Set Y)) :
    ∃ F : OpenPartialHomeomorph Y Y,
      P∈F.source ∧ P∈F.target ∧ F P=P ∧
      F.source⊆(S : Set Y) ∧ F.target⊆(S : Set Y) ∧
      ContDiffOn ℝ ∞ F F.source ∧ ContDiffOn ℝ ∞ F.symm F.target ∧
      EqOn g₁ (pullbackMetric g₂ F) F.source ∧
      ∃ U : Set Y,IsOpen U ∧ P∈U ∧ U⊆F.source ∧
        EqOn F id (((O : Set Y)∩(S : Set Y))∩U) := by
  let W : Set Y := (O : Set Y)∩(S : Set Y)
  have hW : IsOpen W := O.isOpen.inter S.isOpen
  have hPO : P∈frontier (O : Set Y) := by
    rw [hFront]
    exact Or.inl hP
  have hPW : P∈closure W :=
    sourceContact_mem_closure_inter (frontier_subset_closure hPO) (S.isOpen.mem_nhds hPS)
  have hPnot : P∉W := by
    intro hx
    have hNot : P∉(O : Set Y) := by
      rw [frontier,O.isOpen.interior_eq] at hPO
      exact hPO.2
    exact hNot hx.1
  have hWne : W.Nonempty := by
    by_contra h
    have he : W=∅ := not_nonempty_iff_eq_empty.mp h
    simpa only [he,closure_empty,mem_empty_iff_false] using hPW
  obtain ⟨k,a,c,ℓ,b,e1,e2,hData⟩ :=
    exists_native_first_paired_harmonic_kernel_charts (by omega)
      S g₁ hg₁ T₁ hT₁ hSym₁ H₁ hH₁ hOff₁ g₂ hg₂ H₂ hHK₂
      hConn hW inter_subset_right hGreen hW hWne (subset_refl W)
      P hPS hPW hPnot
  obtain ⟨ha,hP1,hP2,he1S,he2S,hAvoid1,hAvoid2,hTarget,hPoint,hComp1,hComp2,
    he1,hei1,he2,hei2,hgChart1,hgChart2,hCoord1,hCoord2,hu1,hu2,
    hLI,hSpan,hB,hBT,hClosure,hInverse,hPairs⟩ := hData
  have hAnn₁ : AnnularGreenGerm (S : Set Y) g₁ H₁ :=
    AnnularGreenGerm.of_native (Nat.succ_pos m) S g₁ hg₁ T₁ hT₁ hSym₁ H₁ hH₁ hOff₁
  obtain ⟨ρ,hρ,hBall,hMetricBall⟩ :=
    paired_physical_charts_annular_metric_continuation hn D0 D O S hExterior hSD
      g₁ g₂ hg₁ hg₂ H₁ H₂ hAnn₁ hAnn₂ hMetric hGreen P hP
      e1 e2 hP1 hP2 he1S he2S hTarget he1 hei1 he2 hei2
      hgChart1 hgChart2 hCoord1 hCoord2
      (fun j => finiteScalarFamily (fun i y => H₁ (y,(a i : Y))) (b j) ∘ e1.symm)
      (fun j => finiteScalarFamily (fun i y => H₂ (y,(a i : Y))) (b j) ∘ e2.symm)
      (fun j => hu1 (b j)) (fun j => hu2 (b j)) hSpan
      ⟨hB,hBT,hInverse,fun j => hPairs (b j)⟩
  have hEqCharts : EqOn e1 e2 (W∩(e1.source∩e2.source)) := by
    intro x hx
    have hxB : e1 x∈e1 '' (W∩(e1.source∩e2.source)) := ⟨x,hx,rfl⟩
    have hxInv : e2.symm (e1 x)=x :=
      (hInverse hxB).symm.trans (e1.left_inv hx.2.1)
    calc
      e1 x=e2 (e2.symm (e1 x)) := (e2.right_inv (hBT hxB).2).symm
      _=e2 x := congrArg e2 hxInv
  obtain ⟨F,hFunc,hInv,hPFs,hPFt,hFix,hFS,hFT,hF,hFi,hIso,U,hU,hPU,hUS,hUFix⟩ :=
    exists_actual_physical_chart_transition_isometry S.isOpen hW e1 e2
      he1S he2S he1 hei1 he2 hei2 hTarget P hP1 hP2 hPoint
      g₁ g₂ ρ hρ hBall hMetricBall hEqCharts
  exact ⟨F,hPFs,hPFt,hFix,hFS,hFT,hF,hFi,hIso,U,hU,hPU,
    fun x hx => (hUS hx).1,hUFix⟩

end WeightedCalderon.PhysicalExterior
