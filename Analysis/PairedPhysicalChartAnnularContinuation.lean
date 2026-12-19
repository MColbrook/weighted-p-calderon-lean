module
public import PhysicalBoundaryRegularLevel
public import AnnularMetricExtensionAtLevel
public import AnnularGreenSmoothChart
public import PairedSourceChartAgreement
/-! Genuine continuation in paired physical charts at the ORIGINAL
boundary point. The source defining function, true exterior negative
side, scalar annular Green laws and overlap pullback agreement are all
derived. The conclusion is an actual open signed target ball, not a
jet or isometry certificate. Codex AI reuses
the attributed paired metric calculus and checked annular continuation. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open Set Filter TopologicalSpace Metric CalderonN CalderonPatch
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "E" => Space (m+1)

theorem paired_physical_charts_annular_metric_continuation
    (hn : 3 ≤ (m+1)) (D0 D : SmoothBoundedDomain (m+1)) (O S : Opens E)
    (hExterior : (O : Set E)=(D.carrier : Set E)\closure (D0.carrier : Set E))
    (hSD : (S : Set E)⊆D.carrier)
    (g1 g2 : MetricField (m+1)) (hg1 : SmoothMetric (S : Set E) g1)
    (hg2 : SmoothMetric (S : Set E) g2)
    (G1 G2 : E×E→ℝ)
    (hAnn1 : AnnularGreenGerm (S : Set E) g1 G1)
    (hAnn2 : AnnularGreenGerm (S : Set E) g2 G2)
    (hMetric : EqOn g1 g2 ((O : Set E)∩(S : Set E)))
    (hGreen : EqOn G1 G2 (OffDiagonal ((O : Set E)∩(S : Set E))))
    (P : E) (hP : P∈frontier (D0.carrier : Set E))
    (e1 e2 : OpenPartialHomeomorph E E)
    (hP1 : P∈e1.source) (hP2 : P∈e2.source)
    (he1S : e1.source⊆(S : Set E)) (he2S : e2.source⊆(S : Set E))
    (hTarget : e1.target=e2.target)
    (he1 : ContDiffOn ℝ ∞ e1 e1.source)
    (hei1 : ContDiffOn ℝ ∞ e1.symm e1.target)
    (he2 : ContDiffOn ℝ ∞ e2 e2.source)
    (hei2 : ContDiffOn ℝ ∞ e2.symm e2.target)
    (hgChart1 : SmoothMetric e1.target (pullbackMetric g1 e1.symm))
    (hgChart2 : SmoothMetric e2.target (pullbackMetric g2 e2.symm))
    (hCoord1 : HarmonicCoordinates e1.target (pullbackMetric g1 e1.symm))
    (hCoord2 : HarmonicCoordinates e2.target (pullbackMetric g2 e2.symm))
    {k : ℕ} (u1 u2 : Fin k→E→ℝ)
    (hu1 : ∀ a,Harmonic e1.target (pullbackMetric g1 e1.symm) (u1 a))
    (hu2 : ∀ a,Harmonic e2.target (pullbackMetric g2 e2.symm) (u2 a))
    (hSpan : ∀ H : Mat (m+1),
      H∈Submodule.span ℝ (range fun a => hessian (u1 a) (e1 P)) ↔
        H.transpose=H ∧ (((pullbackMetric g1 e1.symm) (e1 P))⁻¹*H).trace=0)
    (hOverlap :
      let B:=e1 '' (((O : Set E)∩(S : Set E))∩(e1.source∩e2.source))
      IsOpen B ∧ B⊆e1.target∩e2.target ∧
      EqOn e1.symm e2.symm B ∧ ∀ a,EqOn (u1 a) (u2 a) B) :
    ∃ r : ℝ,0<r ∧ ball (e1 P) r⊆e1.target ∧
      EqOn (pullbackMetric g1 e1.symm) (pullbackMetric g2 e2.symm)
        (ball (e1 P) r) := by
  letI : NeZero (m+1):=⟨by omega⟩
  let W : Set E:=(O : Set E)∩(S : Set E)
  let B : Set E:=e1 '' (W∩(e1.source∩e2.source))
  obtain ⟨hB,hBT,hInverse,hPairs⟩:=hOverlap
  have hW : IsOpen W:=O.isOpen.inter S.isOpen
  have hEqCharts : EqOn e1 e2 (W∩(e1.source∩e2.source)):=by
    intro x hx
    have hxB : e1 x∈B:=⟨x,hx,rfl⟩
    have hxInv : e2.symm (e1 x)=x:=
      (hInverse hxB).symm.trans (e1.left_inv hx.2.1)
    calc
      e1 x=e2 (e2.symm (e1 x)):=(e2.right_inv (hBT hxB).2).symm
      _=e2 x:=congrArg e2 hxInv
  have hM : EqOn (pullbackMetric g1 e1.symm) (pullbackMetric g2 e2.symm) B:=
    paired_chart_metric_agreement e1 e2 hW hEqCharts hMetric
  have hG : EqOn (fun p : E×E => G1 (e1.symm p.1,e1.symm p.2))
      (fun p => G2 (e2.symm p.1,e2.symm p.2)) (OffDiagonal B):=
    paired_chart_green_agreement e1 e2 W hEqCharts hGreen
  have hA1:=AnnularGreenGerm.inSmoothSourceChart S.isOpen hg1 hAnn1 e1 he1S he1 hei1
  have hA2:=AnnularGreenGerm.inSmoothSourceChart S.isOpen hg2 hAnn2 e2 he2S he2 hei2
  obtain ⟨V,s,hV,hqV,hVT,hs,hsq,hDs,hNeg⟩:=
    exists_actual_exterior_regular_level_in_chart D0 D O hExterior e1 he1 hei1
      P hP hP1 (hSD (he1S hP1)) (S.isOpen.inter e2.open_source) ⟨he1S hP1,hP2⟩
  have hNegative : {y∈V | s y<0}⊆B:=by
    intro y hy
    obtain ⟨x,hx,hxy⟩:=hNeg hy
    exact ⟨x,⟨⟨hx.1,hx.2.1.1⟩,hx.2.2,hx.2.1.2⟩,hxy⟩
  have hg2' : SmoothMetric e1.target (pullbackMetric g2 e2.symm):=by
    rw [hTarget]
    exact hgChart2
  have hCoord2' : HarmonicCoordinates e1.target (pullbackMetric g2 e2.symm):=by
    rw [hTarget]
    exact hCoord2
  have hA2' : AnnularGreenGerm e1.target (pullbackMetric g2 e2.symm)
      (fun p : E×E => G2 (e2.symm p.1,e2.symm p.2)):=by
    rw [hTarget]
    exact hA2
  have hu2' : ∀ a,Harmonic e1.target (pullbackMetric g2 e2.symm) (u2 a):=by
    rw [hTarget]
    exact hu2
  exact annular_metric_extension_at_regular_level hn e1.open_target hB
    (fun _ hx => (hBT hx).1) (e1 P) hV hqV hVT s hs hsq hDs hNegative
    hgChart1 hg2' hCoord1 hCoord2' hA1 hA2' hM hG hu1 hu2' hPairs hSpan

end WeightedCalderon.PhysicalExterior
