module
public import FullPaperFiniteApproximation
public import CompactSmoothScalarGermAssembly
/-! The literal local coefficient scope of Lemma 3.2. A true compact global
extension agrees on an open neighborhood; actual residuals and EVERY derivative
are transferred by locality of Frechet differentiation. The earlier global
coefficient theorem remains frozen. Codex AI. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory Filter
open scoped ContDiff ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem coordinatePartial_eventuallyEq {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Space n → E} {x : Space n}
    (i : Fin n) (hfg : f=ᶠ[𝓝 x] g) :
    coordinatePartial i f=ᶠ[𝓝 x] coordinatePartial i g := by
  filter_upwards [hfg.fderiv (𝕜:=ℝ)] with y hy
  exact congrArg (fun L : Space n →L[ℝ] E => L (EuclideanSpace.single i 1)) hy
theorem coordinateWord_eventuallyEq {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Space n → E} {x : Space n}
    (w : List (Fin n)) (hfg : f=ᶠ[𝓝 x] g) :
    coordinateWord w f=ᶠ[𝓝 x] coordinateWord w g := by
  induction w with
  | nil => exact hfg
  | cons i w ih => exact coordinatePartial_eventuallyEq i ih

theorem physicalNormalizedResidual_eventuallyEq_logWeight {n : ℕ}
    (p h : ℝ) (a b : Fin n) (c1 c2 ell theta : Space n → ℝ)
    (W : Space n × ℝ → ℝ) {x : Space n} (hEq : c1=ᶠ[𝓝 x] c2) :
    physicalNormalizedResidual p h a b c1 ell theta W=ᶠ[𝓝 x]
      physicalNormalizedResidual p h a b c2 ell theta W := by
  let v := gradient (approximationWave h a b ell theta W)
  let F1 : Space n → Space n := fun y => (Real.exp (c1 y)*‖v y‖^(p-2)) • v y
  let F2 : Space n → Space n := fun y => (Real.exp (c2 y)*‖v y‖^(p-2)) • v y
  have hF : F1=ᶠ[𝓝 x] F2 := by
    filter_upwards [hEq] with y hy
    simp only [F1,F2,hy]
  have hEach (i : Fin n) :
      coordinatePartial i (fun y => F1 y i)=ᶠ[𝓝 x]
        coordinatePartial i (fun y => F2 y i) :=
    coordinatePartial_eventuallyEq i (hF.mono (fun y hy =>
      congrArg (fun v : Space n => v i) hy))
  have hD : euclideanDivergence F1=ᶠ[𝓝 x] euclideanDivergence F2 := by
    filter_upwards [Filter.eventually_all.2 hEach] with y hy
    exact Finset.sum_congr rfl (fun i _ => hy i)
  filter_upwards [hEq,hD] with y hy hd
  simp only [physicalNormalizedResidual]
  change h^p*Real.exp (-c1 y)*Real.exp (-((p-1)*approximationExponent h a ell y))*
      euclideanDivergence F1 y=
    h^p*Real.exp (-c2 y)*Real.exp (-((p-1)*approximationExponent h a ell y))*
      euclideanDivergence F2 y
  rw [hy,hd]

theorem finite_approximation_local
    {n : ℕ} (p : ℝ) (hp : 1 < p)
    (U : Set (Space (n+2))) (hU : IsOpen U)
    (logWeight : Space (n+2) → ℝ) (hlog : ContDiffOn ℝ ∞ logWeight U)
    (K : Set (Space (n+2))) (hK : IsCompact K) (hKU : K⊆U) (M : ℕ) :
    ∃ (d : SmoothProfileCoefficients (n+2) (profilePeriod p)) (ε : ℝ),
      0 < ε ∧ 0 < profileCutoffRadius p ∧
      let ell := finiteAmplitudeFamily d.ell M
      let theta := finiteAmplitudeFamily d.theta M
      let W := finiteProfileFamily p d.corrector M
      (∀ h : ℝ, 0 < h → h < ε → ∀ x ∈ K,
        profileCutoffRadius p <
          ‖physicalNormalizedGradient h 0 1 (amplitudeFamilyAt ell h)
            (amplitudeFamilyAt theta h) (profileFamilyAt W h) x‖) ∧
      ∀ r : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h < ε →
        (∀ k ≤ r, ∀ is : Fin k → Fin (n+2), ∀ x ∈ K,
          |h ^ k * coordinateWord (List.ofFn is)
            (physicalNormalizedResidual p h 0 1 logWeight (amplitudeFamilyAt ell h)
              (amplitudeFamilyAt theta h) (profileFamilyAt W h)) x|
                ≤ C * h ^ (M+1)) ∧
        scaledCoordinateLInftyCNorm h r K
          (physicalNormalizedResidual p h 0 1 logWeight (amplitudeFamilyAt ell h)
            (amplitudeFamilyAt theta h) (profileFamilyAt W h))
              ≤ ENNReal.ofReal (C * h ^ (M+1)) := by
  obtain ⟨V,hV,hKV,_hVU,B,hB,_hBc,_hBs,hEq⟩ :=
    WeightedCalderon.InterfaceGluing.exists_compact_smooth_scalar_extension_of_local_germs
      K U univ hK hU hKU logWeight
      (fun x hx => ⟨U,hU,hKU hx,logWeight,hlog,fun _ _ => rfl⟩)
  obtain ⟨d,ε,hε,hCut,hGrad,hBounds⟩ := finite_approximation p hp B hB K hK M
  refine ⟨d,ε,hε,hCut,?_⟩
  dsimp only at hGrad hBounds ⊢
  refine ⟨hGrad,?_⟩
  intro r
  obtain ⟨C,hC,hBound⟩ := hBounds r
  refine ⟨C,hC,?_⟩
  intro h hh hs
  let ell := amplitudeFamilyAt (finiteAmplitudeFamily d.ell M) h
  let theta := amplitudeFamilyAt (finiteAmplitudeFamily d.theta M) h
  let W := profileFamilyAt (finiteProfileFamily p d.corrector M) h
  have hPoint : ∀ k ≤ r,∀ is : Fin k → Fin (n+2),∀ x ∈ K,
      |h^k*coordinateWord (List.ofFn is)
        (physicalNormalizedResidual p h 0 1 logWeight ell theta W) x|≤C*h^(M+1) := by
    intro k hk is x hx
    have hLocal : B=ᶠ[𝓝 x] logWeight := by
      filter_upwards [hV.mem_nhds (hKV hx)] with y hy
      exact hEq ⟨mem_univ y,hy⟩
    have hRes := physicalNormalizedResidual_eventuallyEq_logWeight
      p h (0 : Fin (n+2)) 1 B logWeight ell theta W hLocal
    rw [←(coordinateWord_eventuallyEq (List.ofFn is) hRes).self_of_nhds]
    exact (hBound h hh hs).1 k hk is x hx
  refine ⟨hPoint,?_⟩
  rw [scaledCoordinateLInftyCNorm_eq_native]
  apply WeightedCalderon.Profile.scaledCoordinateLInftyCNorm_le h r K hK.measurableSet
    (physicalNormalizedResidual p h 0 1 logWeight ell theta W)
    (C*h^(M+1)) (mul_nonneg hC (pow_nonneg hh.le _))
  simpa only [←coordinateWord_eq_native_slow] using hPoint

end PalomarPaper
