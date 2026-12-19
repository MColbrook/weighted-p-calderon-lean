module
public import PhysicalParametricNormalEndpoint
public import Proof.CalderonN.GeodesicFirstVariation
public import Proof.CalderonN.SphereFrame
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic

/-! Actual physical parametrized normal geodesics satisfy the unit/orthogonal
metric block. The genuine flow law supplies the geodesic variation. Initial
energy and orthogonality are the literal metric data of the parametrized face.
No desired normal block or chart-isometry certificate is assumed. This adapts
the full BoundaryNormalGauss proof to a general physical face map, retaining
OpenAICalderon606ebcb3305a1780744151f8455e6ab81243e8fc BSD-3-Clause attribution.
New Codex AI. Source construction of the shared normal
and a compatible collar is downstream. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Filter Metric CalderonN
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ} [NeZero n]

theorem physicalNormalTimeVelocity_eq_deriv {Q : ℝ × ℝ → X n}
    (hQ : ContDiff ℝ ∞ Q) (s t : ℝ) :
    timeVelocity Q (s,t)=deriv (fun a => Q (s,a)) t :=
  (hasDerivAt_geodesicTime (hQ.differentiable (by simp) (s,t))).deriv.symm

theorem physicalParametricNormalEndpoint_unit_orthogonal
    {g : MetricField n} (hg : SmoothMetric univ g)
    {K : Set (ℝ × X n)} {r : ℝ}
    {F : GeodesicPhase n → ℝ → GeodesicPhase n}
    (hF : GeodesicFlowOn (fun _ => g) K r F) (hr : 0<r)
    (φ ν : P → X n) (hφ : ContDiff ℝ ∞ φ) (hν : ContDiff ℝ ∞ ν)
    (O : Set P) (hO : IsOpen O) (hK : ∀ y∈O,((0 : ℝ),φ y)∈K)
    (hUnit : ∀ y∈O,metricPair g (φ y) (ν y) (ν y)=1)
    (hOrth : ∀ y∈O,∀ v : P,metricPair g (φ y) (ν y) (fderiv ℝ φ y v)=0)
    (y : P) (hy : y∈O) (t : ℝ) (ht : ‖t • ν y‖<r) :
    let f := physicalParametricNormalEndpoint F φ ν
    let D := fderiv ℝ f (y,t)
    metricPair g (f (y,t)) (D (0,1)) (D (0,1))=1 ∧
      ∀ v : P,metricPair g (f (y,t)) (D (0,1)) (D (v,0))=0 := by
  let f := physicalParametricNormalEndpoint F φ ν
  let hf := physicalParametricNormalEndpoint_smooth hF φ ν hφ hν
  let D := fderiv ℝ f (y,t)
  change metricPair g (f (y,t)) (D (0,1)) (D (0,1))=1 ∧
    ∀ v : P,metricPair g (f (y,t)) (D (0,1)) (D (v,0))=0
  by_cases ht₀ : t=0
  · have hf0 : f (y,t)=φ y := by
      rw [ht₀]
      exact physicalParametricNormalEndpoint_rest hF φ ν y (hK y hy)
    have hD : D=(fderiv ℝ φ y).comp (ContinuousLinearMap.fst ℝ P ℝ)+
        (ContinuousLinearMap.snd ℝ P ℝ).smulRight (ν y) := by
      change fderiv ℝ f (y,t)=_
      rw [ht₀]
      exact (physicalParametricNormalEndpoint_hasFDerivAt hF hr φ ν hφ hν O hO hK y hy).fderiv
    have hn : D (0,1)=ν y := by
      rw [hD]
      simp only [add_apply,ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst',ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.coe_snd',map_zero,one_smul,zero_add]
    have htan (v : P) : D (v,0)=fderiv ℝ φ y v := by
      rw [hD]
      simp only [add_apply,ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst',ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.coe_snd',zero_smul,add_zero]
    refine ⟨by rw [hf0,hn];exact hUnit y hy,?_⟩
    intro v
    rw [hf0,hn,htan]
    exact hOrth y hy v
  · have hProbe (v : P) :
        metricPair g (f (y,t)) (D (0,1)) (D (0,1))=1 ∧
          metricPair g (f (y,t)) (D (0,1)) (D (v,0))=0 := by
      let z : ℝ → P := fun s => y+s • v
      let Q : ℝ × ℝ → X n := fun p => f (z p.1,p.2*t)
      have hz : ContDiff ℝ ∞ z := contDiff_const.add (contDiff_id.smul contDiff_const)
      have hz₀ : z 0=y := by simp [z]
      have hQ : ContDiff ℝ ∞ Q := hf.comp
        ((hz.comp contDiff_fst).prodMk (contDiff_snd.mul contDiff_const))
      have hRadial (s : ℝ) : (fun a => Q (s,a))=
          fun a => geodesicEndpoint F ((0,φ (z s)),a • (t • ν (z s))) := by
        funext a
        change geodesicEndpoint F ((0,φ (z s)),(a*t) • ν (z s))=_
        rw [mul_smul]
      have hGood : ∀ᶠ s in 𝓝 (0 : ℝ),z s∈O ∧ ‖t • ν (z s)‖<r := by
        have h₁ := hz.continuous.continuousAt.eventually_mem
          (hz₀.symm ▸ hO.mem_nhds hy)
        have hνz : Continuous (fun s : ℝ => ν (z s)) := hν.continuous.comp hz.continuous
        have hc : Continuous (fun s : ℝ => ‖t • ν (z s)‖) := by
          simp only [norm_smul]
          exact continuous_const.mul hνz.norm
        have h₀ : ‖t • ν (z (0 : ℝ))‖<r := by rwa [hz₀]
        have h₂ : ∀ᶠ s : ℝ in 𝓝 0,‖t • ν (z s)‖<r :=
          (isOpen_lt hc continuous_const).mem_nhds h₀
        exact h₁.and h₂
      have hPath : ∀ᶠ s in 𝓝 (0 : ℝ),
          Q (s,0)=φ (z s) ∧ timeVelocity Q (s,0)=t • ν (z s) ∧
          ∀ a∈Icc (0 : ℝ) 1,Q (s,a)∈(univ : Set (X n)) ∧
            timeVelocity (timeVelocity Q) (s,a)=
              -connection g (Q (s,a)) (timeVelocity Q (s,a)) (timeVelocity Q (s,a)) := by
        filter_upwards [hGood] with s hs
        have hvel : t • ν (z s)∈closedBall (0 : X n) r := mem_closedBall_zero_iff.mpr hs.2.le
        have hpK : ((0 : ℝ),φ (z s))∈K := hK (z s) hs.1
        have h := hF.radial_geodesic hpK hvel
        have hQ₀ : Q (s,0)=φ (z s) := by
          have hh := congrFun (hRadial s) 0
          change Q (s,0)=geodesicEndpoint F ((0,φ (z s)),(0 : ℝ) • (t • ν (z s))) at hh
          rw [zero_smul,hF.endpoint_rest hpK] at hh
          exact hh
        refine ⟨hQ₀,(physicalNormalTimeVelocity_eq_deriv hQ s 0).trans ?_,fun a ha => ⟨mem_univ _,?_⟩⟩
        · rw [hRadial]
          exact h.2.1
        · have hvEq : (fun a => timeVelocity Q (s,a))=deriv (fun a => Q (s,a)) :=
            funext fun a => physicalNormalTimeVelocity_eq_deriv hQ s a
          rw [physicalNormalTimeVelocity_eq_deriv (contDiff_timeVelocity hQ),hvEq]
          let c : ℝ → X n := fun a => geodesicEndpoint F ((0,φ (z s)),a • (t • ν (z s)))
          have hAcc : deriv (deriv c) a=-connection g (c a) (deriv c a) (deriv c a) := h.2.2 a ha
          have hc : (fun a => Q (s,a))=c := hRadial s
          rw [←hc] at hAcc
          rw [physicalNormalTimeVelocity_eq_deriv hQ]
          exact hAcc
      have hIni : (fun s => metricPair g (Q (s,0)) (timeVelocity Q (s,0)) (timeVelocity Q (s,0))/2)
          =ᶠ[𝓝 (0 : ℝ)] fun _ => t^2/2 := by
        filter_upwards [hPath.and hGood] with s hs
        rw [hs.1.1,hs.1.2.1,metricPair_smul_same,hUnit (z s) hs.2.1,mul_one]
      have hQ₀ := hPath.self_of_nhds
      have hzD : HasDerivAt z v 0 := by
        simpa only [id_eq,one_smul,zero_add] using
          HasDerivAt.fun_add (hasDerivAt_const (0 : ℝ) y) ((hasDerivAt_id (0 : ℝ)).smul_const v)
      have hφD : HasFDerivAt φ (fderiv ℝ φ y) (z 0) := by
        simpa only [hz₀] using (hφ.differentiable (by simp) y).hasFDerivAt
      have hφzD : HasDerivAt (fun s => φ (z s)) (fderiv ℝ φ y v) 0 :=
        hφD.comp_hasDerivAt 0 hzD
      have hZvar : pathVariation Q (0,0)=fderiv ℝ φ y v := by
        have hSame : (fun s => Q (s,0))=ᶠ[𝓝 (0 : ℝ)] fun s => φ (z s) := hPath.mono fun _ hs => hs.1
        exact (hasDerivAt_variation_slice (hQ.differentiable (by simp) (0,0))).unique
          (hφzD.congr_of_eventuallyEq hSame)
      have hEnd : Q (0,1)=f (y,t) := by simp [Q,z]
      have htEnd : timeVelocity Q (0,1)=t • D (0,1) := by
        have hMul : HasDerivAt (fun a : ℝ => a*t) t 1 := by
          simpa only [id_eq,one_mul] using (hasDerivAt_id (1 : ℝ)).mul_const t
        have hc : HasDerivAt (fun a : ℝ => (z 0,a*t)) ((0 : P),t) 1 :=
          (hasDerivAt_const (1 : ℝ) (z 0)).prodMk hMul
        have hD : HasFDerivAt f D (z 0,1*t) := by
          simpa only [hz₀,one_mul] using (hf.differentiable (by simp) (y,t)).hasFDerivAt
        have hComp : HasDerivAt (fun a => Q (0,a)) (D (0,t)) 1 := by
          change HasDerivAt (f ∘ fun a => (z 0,a*t)) _ _
          exact hD.comp_hasDerivAt 1 hc
        have h := (hasDerivAt_geodesicTime (hQ.differentiable (by simp) (0,1))).unique hComp
        rwa [show ((0,t) : P × ℝ)=t • ((0 : P),(1 : ℝ)) by simp,map_smul] at h
      have hvEnd : pathVariation Q (0,1)=D (v,0) := by
        have hc : HasDerivAt (fun s : ℝ => (z s,1*t)) (v,(0 : ℝ)) 0 :=
          hzD.prodMk (hasDerivAt_const (0 : ℝ) (1*t))
        have hD : HasFDerivAt f D (z 0,1*t) := by
          simpa only [hz₀,one_mul] using (hf.differentiable (by simp) (y,t)).hasFDerivAt
        have hComp : HasDerivAt (fun s => Q (s,1)) (D (v,0)) 0 := by
          change HasDerivAt (f ∘ fun s => (z s,1*t)) _ _
          exact hD.comp_hasDerivAt 0 hc
        exact (hasDerivAt_variation_slice (hQ.differentiable (by simp) (0,1))).unique hComp
      have hSpeed := geodesic_squaredSpeed_eq_initial isOpen_univ hg hQ hQ₀.2.2
        (show (1 : ℝ)∈Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
      rw [hEnd,htEnd,hQ₀.1,hQ₀.2.1,hz₀,metricPair_smul_same,
        metricPair_smul_same,hUnit y hy,mul_one] at hSpeed
      have hVariation := (geodesic_firstVariation isOpen_univ hg hQ (hPath.mono fun _ hs => hs.2.2)).unique
        ((hasDerivAt_const (0 : ℝ) (t^2/2)).congr_of_eventuallyEq hIni)
      rw [hEnd,htEnd,hvEnd,hQ₀.1,hQ₀.2.1,hz₀,hZvar,metricPair_smul_left,
        metricPair_smul_left,hOrth y hy v,mul_zero,sub_zero] at hVariation
      exact ⟨(mul_left_cancel₀ (pow_ne_zero 2 ht₀)) (hSpeed.trans (mul_one _).symm),
        (mul_eq_zero.mp hVariation).resolve_left ht₀⟩
    exact ⟨(hProbe 0).1,fun v => (hProbe v).2⟩

end WeightedCalderon.GreenSource
