module
public import PhysicalParametricNormalEndpoint
public import PhysicalNormalLinearization
public import PhysicalParametricNormalVariation
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Tactic

/-! A genuine local inverse for a parametrized endpoint of the SAME physical
geodesic flow. The derivative is computed from the actual endpoint laws, and
its bijectivity is proved from the true flat tangent derivative and a nonzero
transverse normal. The inverse function theorem constructs both smooth local
maps. This generic factory retains its exact endpoint expression; the source
atlas/metric will discharge its concrete tangent and transverse hypotheses in
a separate wrapper. No local inverse or normal-chart certificate is an input.
New Codex AI, reusing the attributed pinned endpoint
calculus and Mathlib smooth inverse function theorem. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

theorem exists_parametric_physical_normal_chart
    {g : MetricField (m+1)} {K : Set (ℝ × X (m+1))} {r : ℝ}
    {F : GeodesicPhase (m+1) → ℝ → GeodesicPhase (m+1)}
    (hF : GeodesicFlowOn (fun _ => g) K r F) (hr : 0 < r)
    (φ ν : X m → X (m+1)) (hφ : ContDiff ℝ ∞ φ) (hν : ContDiff ℝ ∞ ν)
    (O : Set (X m)) (hO : IsOpen O) (hK : ∀ p∈O,((0 : ℝ),φ p)∈K)
    (p : X m) (hp : p∈O)
    (B : X (m+1) →L[ℝ] X (m+1)) (hB : Function.Bijective B)
    (s : X (m+1)) (hs : s (Fin.last m)≠0)
    (hφD : fderiv ℝ φ p=B.comp
      (SobolevSpace.Boundary.Geometry.SurfaceMeasure.flatEmbeddingContinuousLinearMap (n := m)))
    (hνp : ν p=B s) :
    ∃ e : OpenPartialHomeomorph (X m × ℝ) (X (m+1)),
      (p,0)∈e.source ∧ (e : X m × ℝ → X (m+1))=physicalParametricNormalEndpoint F φ ν ∧
      e.source ⊆ O ×ˢ (univ : Set ℝ) ∧ e (p,0)=φ p ∧ φ p∈e.target ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      EqOn (fun q => e (q,0)) φ {q | (q,0)∈e.source} := by
  let f := physicalParametricNormalEndpoint F φ ν
  let L := (fderiv ℝ φ p).comp (ContinuousLinearMap.fst ℝ (X m) ℝ)+
    (ContinuousLinearMap.snd ℝ (X m) ℝ).smulRight (ν p)
  have hf : ContDiff ℝ ∞ f := physicalParametricNormalEndpoint_smooth hF φ ν hφ hν
  have hfD : HasFDerivAt f L (p,0) :=
    physicalParametricNormalEndpoint_hasFDerivAt hF hr φ ν hφ hν O hO hK p hp
  have hL : Function.Bijective L := by
    dsimp only [L]
    rw [hφD,hνp]
    exact physical_normal_linearization_bijective B hB s hs
  let T := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hL.1)
    (LinearMap.range_eq_top.mpr hL.2)
  have hfD' : HasFDerivAt f (T : X m × ℝ →L[ℝ] X (m+1)) (p,0) := hfD
  let e₀ := hf.contDiffAt.toOpenPartialHomeomorph f hfD' (by simp)
  have hp₀ := hf.contDiffAt.mem_toOpenPartialHomeomorph_source hfD' (by simp)
  let V := (O ×ˢ (univ : Set ℝ)) ∩
    (fderiv ℝ f) ⁻¹' {L | ContinuousLinearMap.IsInvertible L}
  have hV : IsOpen V := (hO.prod isOpen_univ).inter
    (ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage (hf.continuous_fderiv (by simp)))
  have hpV : (p,0)∈V := ⟨⟨hp,mem_univ _⟩,by
    change (fderiv ℝ f (p,0)).IsInvertible
    rw [hfD'.fderiv]
    exact ⟨T,rfl⟩⟩
  let e := e₀.restr V
  have heS : e.source=e₀.source ∩ V := e₀.restr_source' V hV
  have hpE : (p,0)∈e.source := heS.symm ▸ ⟨hp₀,hpV⟩
  have hRest : e (p,0)=φ p := physicalParametricNormalEndpoint_rest hF φ ν p (hK p hp)
  refine ⟨e,hpE,rfl,?_,hRest,?_,hf.contDiffOn,?_,?_⟩
  · intro q hq
    exact (show q∈e₀.source ∩ V from heS ▸ hq).2.1
  · simpa only [hRest] using e.map_source hpE
  · intro y hy
    have hx : e.symm y∈e₀.source ∩ V := heS ▸ e.map_target hy
    obtain ⟨A,hA⟩ := hx.2.2
    have hfd := (hf.differentiable (by simp) (e.symm y)).hasFDerivAt
    exact (e.contDiffAt_symm hy (hA ▸ hfd) hf.contDiffAt).contDiffWithinAt
  · intro q hq
    have hqO : q∈O := (show (q,0)∈e₀.source ∩ V from heS ▸ hq).2.1.1
    exact physicalParametricNormalEndpoint_rest hF φ ν q (hK q hqO)

end WeightedCalderon.GreenSource
