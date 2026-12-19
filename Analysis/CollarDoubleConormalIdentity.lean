module
public import CollarImageConormalLoad

/-! Actual double physical conormal kernel identity for the SAME
cutoff inverse. A genuine C2 representative of its actual coherent
image is constructed internally, compact weak equations give its first
Gauss--Green load identity, and true derivative-word source/readout
identities give the second boundary integral. All surface/bulk
integrability and both minus signs are proved. No DN kernel,
conormal, source-cancellation or boundary-evaluation certificate is
assumed. New Codex AI assembly, with attributed
actual native source/Morrey/Riesz/normal/Gauss--Green foundations reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric WeightedCalderon.SobolevLift
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology Distributions Gradient
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩
local instance : NeZero (m+1) := ⟨by omega⟩
local instance (D : SmoothBoundedDomain (m+1)) : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))) := D.geometricAtlas
local instance : Fact (1 ≤ ENNReal.ofReal (((2*(m+1) : ℕ) : ℝ))) := ⟨by
  apply ENNReal.one_le_ofReal.mpr
  exact_mod_cast (show 1 ≤ 2*(m+1) by omega)⟩
local notation "σ" => (((2*(m+1) : ℕ) : ℝ))

 theorem actual_coherent_inverse_double_conormal_identity
    (D : SmoothBoundedDomain (m+1))
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
    (R : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) →L[ℝ]
      H¹₀((D.carrier : Set (Space (m+1)))))
    (hsym : ∀ F H : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))),
      ⟪baseCoordCLM (R F),H⟫_ℝ=⟪F,baseCoordCLM (R H)⟫_ℝ)
    (V : Set (Space (m+1)))
    (hR : ∀ z,∀ ρ : 𝓓((⊤ : Opens (Space (m+1))),ℝ),tsupport ρ.toFun ⊆ V →
      ∀ v : H¹₀((D.carrier : Set (Space (m+1)))),
      variableCoeffForm (multiplicationCoefficientOperator
        (w1MatrixBase (globalSmoothTensorGraph D G hG 1))) (R z) (cutoffH10 D.carrier.isOpen ρ v)=0)
    (ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (N : Set (Space (m+1))) (hN : IsOpen N) (hNV : N ⊆ V)
    (hψone : EqOn ψ.toFun (fun _ => 1) N)
    (A : (j : ℕ) → (readoutRangeClosure (baseCoordCLM.comp R)).toSubmodule →L[ℝ]
      W^{j+1,ENNReal.ofReal σ}((D.carrier : Set (Space (m+1)))))
    (hA : ∀ j z,baseRepresentative (A j z)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] fun x => ψ.toFun x*z.val x)
    (e f : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)))
    (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm)
    (hf : ContDiff ℝ ∞ f) (hfi : ContDiff ℝ ∞ f.symm) (k l : Fin (m+1))
    (hsideE : ∀ x ∈ e.source,x ∈ (D.carrier : Set (Space (m+1))) ↔ 0<e x k)
    (hsideF : ∀ y ∈ f.source,y ∈ (D.carrier : Set (Space (m+1))) ↔ 0<f y l)
    (atest btest : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (ha : tsupport atest.toFun ⊆ N ∩ e.source) (hb : tsupport btest.toFun ⊆ N ∩ f.source) :
    let L := baseCoordCLM.comp R
    let F := matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) G hG
    let MF := mulLpLeft (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) ψ) (F btest)
    let ν := SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure (D.carrier : Set (Space (m+1)))
    (∀ x,Integrable (fun y => btest.toFun y*coherentImageConormalKernel L A G e f k l (x,y)) ν) ∧
      Integrable (fun x => F atest x*baseCoordCLM (cutoffH10 D.carrier.isOpen ψ (R MF)) x)
        (domainMeasure D.carrier) ∧
      Integrable (fun x => atest.toFun x*(∫ y,btest.toFun y*coherentImageConormalKernel L A G e f k l (x,y) ∂ν)) ν ∧
      -(∫ x,F atest x*baseCoordCLM (cutoffH10 D.carrier.isOpen ψ (R MF)) x ∂domainMeasure D.carrier)=
        ∫ x,atest.toFun x*(∫ y,btest.toFun y*coherentImageConormalKernel L A G e f k l (x,y) ∂ν) ∂ν := by
  let L := baseCoordCLM.comp R
  let F := matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) G hG
  let MF := mulLpLeft (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) ψ) (F btest)
  let U := cutoffH10 D.carrier.isOpen ψ (R MF)
  let ν := SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure (D.carrier : Set (Space (m+1)))
  let z := readoutDenseMap L MF
  have hcoh j k z := (hA j z).trans (hA k z).symm
  obtain ⟨g,hg,_hgc,hgz,hUg,hload⟩ := actual_coherent_image_source_conormal_load
    D G hG R V hR ψ N hN hNV hψone A hA (F btest)
  have hgg := hload atest (ha.trans inter_subset_left)
  have hread (x : Space (m+1)) := coherentImageKernelWord_load_conormal_readout
    D G hG R hsym V hR ψ N hN hNV hψone A hA e f hf hfi k l hsideF btest hb x
  have hbulk : (fun x => F atest x*g x) =ᵐ[domainMeasure D.carrier]
      fun x => F atest x*baseCoordCLM U x := by
    filter_upwards [hUg] with x hx
    rw [hx]
  have hboundary : ∀ᵐ x ∂ν,x ∈ frontier (D.carrier : Set (Space (m+1))) :=
    ae_restrict_mem isClosed_frontier.measurableSet
  have hs : (fun x => atest.toFun x*SobolevSpace.Trace.C1.normalFlux (Ω := D.carrier)
        (classicalSmoothMatrixFlux G g) x) =ᵐ[ν]
      fun x => -(atest.toFun x*(∫ y,btest.toFun y*coherentImageConormalKernel L A G e f k l (x,y) ∂ν)) := by
    filter_upwards [hboundary] with x hxb
    by_cases hz : atest.toFun x=0
    · simp only [hz,zero_mul,neg_zero]
    · have hxe : x∈e.source := (ha (subset_tsupport atest.toFun hz)).2
      rw [morreyImage_extension_actual_chart_conormal D.carrier.isOpen A hcoh G z g hg hgz
        e he hei k hsideE x hxe hxb,(hread x).2,mul_neg]
  refine ⟨fun x => (hread x).1,hgg.1.congr hbulk,?_,?_⟩
  · have hh := hgg.2.1.congr hs
    apply hh.neg.congr
    filter_upwards with x
    change -(-(atest.toFun x*(∫ y,btest.toFun y*coherentImageConormalKernel L A G e f k l (x,y) ∂ν))) = _
    exact neg_neg _
  · calc
      _ = -(∫ x,F atest x*g x ∂domainMeasure D.carrier) := congrArg Neg.neg (integral_congr_ae hbulk).symm
      _ = -(∫ x,atest.toFun x*SobolevSpace.Trace.C1.normalFlux (Ω := D.carrier)
          (classicalSmoothMatrixFlux G g) x ∂ν) := congrArg Neg.neg hgg.2.2
      _ = -(∫ x,-(atest.toFun x*(∫ y,btest.toFun y*coherentImageConormalKernel L A G e f k l (x,y) ∂ν)) ∂ν) :=
        congrArg Neg.neg (integral_congr_ae hs)
      _ = _ := by rw [integral_neg,neg_neg]

end WeightedCalderon.GreenSource
