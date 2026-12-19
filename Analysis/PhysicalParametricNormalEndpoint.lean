module
public import Proof.CalderonN.GeodesicEndpoint
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-! A parametrized PHYSICAL normal endpoint retaining the actual geodesic flow.
Smoothness, boundary values and the true full derivative at height zero are
proved from genuine flow laws and the actual boundary parametrization. No
normal-coordinate, inverse, normal-block or geodesic certificate is supplied.
This generic calculus layer precedes the physical source factory. The derivative
proof adapts the pinned BoundaryNormalChart endpointPair argument to a general
parametrized physical face (OpenAICalderon606ebcb3305a1780744151f8455e6ab81243e8fc,
BSD-3-Clause). New Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Filter CalderonN
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ}

def physicalParametricNormalEndpoint
    (F : GeodesicPhase n → ℝ → GeodesicPhase n) (φ ν : P → X n)
    (q : P × ℝ) : X n := geodesicEndpoint F ((0,φ q.1),q.2 • ν q.1)

theorem physicalParametricNormalEndpoint_smooth
    {g : MetricField n} {K : Set (ℝ × X n)} {r : ℝ}
    {F : GeodesicPhase n → ℝ → GeodesicPhase n}
    (hF : GeodesicFlowOn (fun _ => g) K r F)
    (φ ν : P → X n) (hφ : ContDiff ℝ ∞ φ) (hν : ContDiff ℝ ∞ ν) :
    ContDiff ℝ ∞ (physicalParametricNormalEndpoint F φ ν) :=
  hF.contDiff_endpoint.comp
    ((contDiff_const.prodMk (hφ.comp contDiff_fst)).prodMk
      (contDiff_snd.smul (hν.comp contDiff_fst)))

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem physicalParametricNormalEndpoint_rest
    {g : MetricField n} {K : Set (ℝ × X n)} {r : ℝ}
    {F : GeodesicPhase n → ℝ → GeodesicPhase n}
    (hF : GeodesicFlowOn (fun _ => g) K r F)
    (φ ν : P → X n) (p : P) (hp : ((0 : ℝ),φ p)∈K) :
    physicalParametricNormalEndpoint F φ ν (p,0)=φ p := by
  simpa only [physicalParametricNormalEndpoint,zero_smul] using hF.endpoint_rest hp

theorem physicalParametricNormalEndpoint_hasFDerivAt
    {g : MetricField n} {K : Set (ℝ × X n)} {r : ℝ}
    {F : GeodesicPhase n → ℝ → GeodesicPhase n}
    (hF : GeodesicFlowOn (fun _ => g) K r F) (hr : 0<r)
    (φ ν : P → X n) (hφ : ContDiff ℝ ∞ φ) (hν : ContDiff ℝ ∞ ν)
    (O : Set P) (hO : IsOpen O) (hK : ∀ p∈O,((0 : ℝ),φ p)∈K)
    (p : P) (hp : p∈O) :
    HasFDerivAt (physicalParametricNormalEndpoint F φ ν)
      ((fderiv ℝ φ p).comp (ContinuousLinearMap.fst ℝ P ℝ)+
        (ContinuousLinearMap.snd ℝ P ℝ).smulRight (ν p)) (p,0) := by
  let E := physicalParametricNormalEndpoint F φ ν
  have hE : ContDiff ℝ ∞ E := physicalParametricNormalEndpoint_smooth hF φ ν hφ hν
  let D := fderiv ℝ E (p,0)
  have hD : HasFDerivAt E D (p,0) := (hE.differentiable (by simp) (p,0)).hasFDerivAt
  have hRest : (fun y : P => E (y,0))=ᶠ[𝓝 p] φ := by
    filter_upwards [hO.mem_nhds hp] with y hy
    exact physicalParametricNormalEndpoint_rest hF φ ν y (hK y hy)
  have hA : D.comp (ContinuousLinearMap.inl ℝ P ℝ)=fderiv ℝ φ p := by
    have hIn : HasFDerivAt (fun y : P => (y,(0 : ℝ)))
        (ContinuousLinearMap.inl ℝ P ℝ) p :=
      (hasFDerivAt_id p).prodMk (hasFDerivAt_const (0 : ℝ) p)
    exact ((hD.comp p hIn).congr_of_eventuallyEq hRest.symm).unique
      ((hφ.differentiable (by simp) p).hasFDerivAt)
  let V (v : X n) := geodesicEndpoint F ((0,φ p),v)
  have hV : ContDiff ℝ ∞ V :=
    hF.contDiff_endpoint.comp (contDiff_const.prodMk contDiff_id)
  have hDV : HasFDerivAt V (ContinuousLinearMap.id ℝ (X n)) 0 := by
    have he : fderiv ℝ V 0=ContinuousLinearMap.id ℝ (X n) :=
      hF.endpoint_fderiv_at_rest hr (hK p hp)
    simpa only [he] using (hV.differentiable (by simp) (0 : X n)).hasFDerivAt
  have hLin : HasDerivAt (fun t : ℝ => t • ν p) (ν p) 0 := by
    simpa only [id_eq,one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const (ν p)
  have hDV' : HasFDerivAt V (ContinuousLinearMap.id ℝ (X n)) ((0 : ℝ) • ν p) := by
    simpa only [zero_smul] using hDV
  have hVertical : HasDerivAt (fun t : ℝ => E (p,t)) (ν p) 0 := by
    simpa only [Function.comp_def,E,physicalParametricNormalEndpoint,
      ContinuousLinearMap.id_apply] using hDV'.comp_hasDerivAt 0 hLin
  have hIn : HasDerivAt (fun t : ℝ => (p,t)) ((0 : P),(1 : ℝ)) 0 :=
    (hasDerivAt_const (0 : ℝ) p).prodMk (hasDerivAt_id (0 : ℝ))
  have hB : D (0,1)=ν p := (hD.comp_hasDerivAt 0 hIn).unique hVertical
  have hDE : D=(fderiv ℝ φ p).comp (ContinuousLinearMap.fst ℝ P ℝ)+
      (ContinuousLinearMap.snd ℝ P ℝ).smulRight (ν p) := by
    apply ContinuousLinearMap.ext
    rintro ⟨v,t⟩
    have h₁ := DFunLike.congr_fun hA v
    change D (v,0)=fderiv ℝ φ p v at h₁
    have h₂ : D (0,t)=t • ν p := by
      rw [show ((0,t) : P × ℝ)=t • ((0 : P),(1 : ℝ)) by simp,map_smul,hB]
    change D (v,t)=fderiv ℝ φ p v+t • ν p
    rw [show ((v,t) : P × ℝ)=(v,0)+(0,t) by simp,map_add,h₁,h₂]
  simpa only [hDE] using hD

end WeightedCalderon.GreenSource
