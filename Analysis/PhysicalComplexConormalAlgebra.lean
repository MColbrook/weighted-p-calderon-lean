module
public import PhysicalFamilyConormalTrace
public import PhysicalRealImaginaryPair

/-! True intrinsic physical conormal readouts are linear in the actual
smooth scalar solution. The complex pair equals the genuine normal curve
derivative times the constructed metric/density factor. Codex AI
Codex AI; actual Piola/normal-flux and ordinary derivative
identities are reused, not assumed as a response certificate. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN CalderonPatch CalderonPatch.BoundaryLayer
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local instance : NeZero (n+1) := ⟨by omega⟩

 theorem physicalFamilyConormalTrace_sub
    (D : SmoothBoundedDomain (n+1)) (hn : 2<n+1)
    (A : MetricField (n+1)) (hA : SmoothMetric univ A)
    (E : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (hE : ContDiff ℝ ∞ E) (hEi : ContDiff ℝ ∞ E.symm)
    (hG : SmoothMetric E.source (pullbackMetric (conductivityMetricField A) E))
    (hN : HasNormalMetricBlock (0:Fin (n+1)) (pullbackMetric (conductivityMetricField A) E) E.source)
    (hSide : ∀ z∈E.source,E z∈(D.carrier : Set (X (n+1))) ↔ 0<z 0)
    (f g : X n × X (n+1) → ℝ)
    (hf : ∀ ν,ContDiff ℝ ∞ (fun x => f (ν,x)))
    (hg : ∀ ν,ContDiff ℝ ∞ (fun x => g (ν,x)))
    {q : X n × X n} (hq : signedLayerCoordinates (q.2,(0:ℝ))∈E.source) :
    physicalFamilyConormalTrace D A E (fun z => f z-g z) q=
      physicalFamilyConormalTrace D A E f q-physicalFamilyConormalTrace D A E g q := by
  rw [physicalFamilyConormalTrace_eq_factor_normal D hn A hA E hE hEi hG hN hSide _
        (fun ν => (hf ν).sub (hg ν)) hq,
    physicalFamilyConormalTrace_eq_factor_normal D hn A hA E hE hEi hG hN hSide f hf hq,
    physicalFamilyConormalTrace_eq_factor_normal D hn A hA E hE hEi hG hN hSide g hg hq]
  have hγ : ContDiff ℝ ∞ (fun t : ℝ => E (signedLayerCoordinates (q.2,t))) :=
    hE.comp (signedLayerCoordinates.contDiff.comp (contDiff_const.prodMk contDiff_id))
  simp only [physicalFamilyNormalTrace]
  have hSub := deriv_fun_sub (((hf q.1).comp hγ).differentiable (by simp) 0)
    (((hg q.1).comp hγ).differentiable (by simp) 0)
  simp only [Function.comp_def,Pi.sub_apply] at hSub
  rw [hSub]
  ring

theorem physicalComplexConormal_eq_factor_deriv
    (D : SmoothBoundedDomain (n+1)) (hn : 2<n+1)
    (A : MetricField (n+1)) (hA : SmoothMetric univ A)
    (E : OpenPartialHomeomorph (X (n+1)) (X (n+1)))
    (hE : ContDiff ℝ ∞ E) (hEi : ContDiff ℝ ∞ E.symm)
    (hG : SmoothMetric E.source (pullbackMetric (conductivityMetricField A) E))
    (hN : HasNormalMetricBlock (0:Fin (n+1)) (pullbackMetric (conductivityMetricField A) E) E.source)
    (hSide : ∀ z∈E.source,E z∈(D.carrier : Set (X (n+1))) ↔ 0<z 0)
    (f : X n × X (n+1) → ℂ) (hf : ∀ ν,ContDiff ℝ ∞ (fun x => f (ν,x)))
    {q : X n × X n} (hq : signedLayerCoordinates (q.2,(0:ℝ))∈E.source) :
    realImagPair
      (physicalFamilyConormalTrace D A E (fun z => (f z).re))
      (physicalFamilyConormalTrace D A E (fun z => (f z).im)) q=
      (-normalMetricPhysicalFluxFactor E (conductivityMetricField A)
        (signedLayerCoordinates (q.2,0))) •
          deriv (fun t : ℝ => f (q.1,E (signedLayerCoordinates (q.2,t)))) 0 := by
  have hγ : ContDiff ℝ ∞ (fun t : ℝ => E (signedLayerCoordinates (q.2,t))) :=
    hE.comp (signedLayerCoordinates.contDiff.comp (contDiff_const.prodMk contDiff_id))
  have hd := ((hf q.1).comp hγ).differentiable (by simp) (0:ℝ)
  have hr := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hd.hasDerivAt).deriv
  have hi := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hd.hasDerivAt).deriv
  simp only [Function.comp_def] at hr hi
  unfold realImagPair
  rw [physicalFamilyConormalTrace_eq_factor_normal D hn A hA E hE hEi hG hN hSide _
        (fun ν => Complex.reCLM.contDiff.comp (hf ν)) hq,
    physicalFamilyConormalTrace_eq_factor_normal D hn A hA E hE hEi hG hN hSide _
        (fun ν => Complex.imCLM.contDiff.comp (hf ν)) hq]
  simp only [physicalFamilyNormalTrace]
  change ((-normalMetricPhysicalFluxFactor E (conductivityMetricField A) (signedLayerCoordinates (q.2,0))*
    deriv (Complex.reCLM ∘ (fun t : ℝ => f (q.1,E (signedLayerCoordinates (q.2,t))))) 0 : ℝ):ℂ)+
    Complex.I*((-normalMetricPhysicalFluxFactor E (conductivityMetricField A) (signedLayerCoordinates (q.2,0))*
    deriv (Complex.imCLM ∘ (fun t : ℝ => f (q.1,E (signedLayerCoordinates (q.2,t))))) 0 : ℝ):ℂ)=_
  simp only [Function.comp_def]
  rw [hr,hi]
  apply Complex.ext <;> simp [Complex.smul_re,Complex.smul_im] <;> ring

end WeightedCalderon.GreenSource
