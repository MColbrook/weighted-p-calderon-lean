module
public import HalfspaceHilbertTraceKernel
public import PDE.Spaces.Sobolev.GraphSpace.Operators.Cutoff
public import PDE.Spaces.Sobolev.Localization.Cutoff.ZeroBoundary

/-! True compact multiplication commutes with the actual halfspace trace.
The literal boundary multiplier is constructed from its genuine bounded
compact continuous boundary representative. Both actual CLMs agree on the
genuine smooth dense core by the proved continuous-representative trace
identity. Their continuity gives the true formula for every Sobolev state.
The native Hilbert version uses explicit equal-exponent graph transports.
No unknown continuity, finite halfspace measure or trace multiplier field.
Reuse: PDEAtlas Team Apache-2.0 C1.ZeroTrace.Localization's actual multiplier
and density proof at immutable 5667695a5658fd715b2b0066e961f33fe056b258;
here the actual unbounded halfspace core replaces the bounded C1 atlas.
New proof assembly: Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace
open scoped ENNReal NNReal Sobolev Topology Distributions
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

 theorem halfspace_traceLp_cutoff_ae {m : ℕ} (p : ℝ)
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (ψ : 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (U : WkpSpaceOn (m+1) 1 (ENNReal.ofReal p) (HalfSpace.upper (m+1))) :
    (traceLp m p hp.le (cutoffCLM ψ U) : EuclideanSpace ℝ (Fin m) → ℝ)
      =ᵐ[volume] fun y => ψ.toFun (joinTangentialNormal (y,0))*traceLp m p hp.le U y := by
  let β : EuclideanSpace ℝ (Fin m) → ℝ := fun y => ψ.toFun (joinTangentialNormal (y,0))
  have hβ : MemLp β ∞ volume :=
    SobolevSpace.VectorValued.Trace.HalfSpace.boundaryValue_memLp ψ.contDiff.continuous ψ.hasCompactSupport ∞
  let M : Lp ℝ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin m))) →L[ℝ]
      Lp ℝ (ENNReal.ofReal p) volume :=
    (ContinuousLinearMap.mul ℝ ℝ).holderL volume ∞ (ENNReal.ofReal p) (ENNReal.ofReal p) (hβ.toLp β)
  have hM (g : Lp ℝ (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
      (M g : EuclideanSpace ℝ (Fin m) → ℝ)=ᵐ[volume] fun y => β y*g y := by
    filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder
      (r := ENNReal.ofReal p) (hβ.toLp β) g,hβ.coeFn_toLp] with y hy hb
    change M g y=(hβ.toLp β) y*g y at hy
    rw [hb] at hy
    exact hy
  have heq : (traceLp m p hp.le).comp (cutoffCLM ψ)=M.comp (traceLp m p hp.le) := by
    apply DFunLike.coe_injective
    apply (denseRange_globalTestFunctionToUpperW1pLinear m p).equalizer
      ((traceLp m p hp.le).comp (cutoffCLM ψ)).continuous
      (M.comp (traceLp m p hp.le)).continuous
    funext φ
    have hb : (wkpBaseCoordinateCLM (globalTestFunctionToUpperW1pLinear m p φ) :
        EuclideanSpace ℝ (Fin (m+1)) → ℝ)=ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] φ.1.toFun := by
      rw [globalTestFunctionToUpperW1pLinear_eq_mk]
      simpa only [wkpBaseCoordinateCLM_apply,baseIndex_toList,PDE.iteratedPartialDeriv] using
        mkWkpSpaceOnOfContDiff_apply_ae (Ω := HalfSpace.upper (m+1)) φ.1.toFun
          φ.1.contDiff φ.1.hasCompactSupport (baseIndex (m+1) 1)
    have hbcut : (wkpBaseCoordinateCLM (cutoffCLM ψ (globalTestFunctionToUpperW1pLinear m p φ)) :
        EuclideanSpace ℝ (Fin (m+1)) → ℝ)=ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
          fun x => ψ.toFun x*φ.1.toFun x := by
      filter_upwards [cutoffCLM_base_apply_ae ψ (globalTestFunctionToUpperW1pLinear m p φ),hb] with x hx hy
      exact hx.trans (congrArg (ψ.toFun x*·) hy)
    have hl := halfspace_traceLp_eq_continuous_representative p hp
      (cutoffCLM ψ (globalTestFunctionToUpperW1pLinear m p φ))
      (ψ.contDiff.continuous.mul φ.1.contDiff.continuous)
      hbcut
    have hr := halfspace_traceLp_eq_continuous_representative p hp
      (globalTestFunctionToUpperW1pLinear m p φ) φ.1.contDiff.continuous hb
    apply Lp.ext
    filter_upwards [hl,hM (traceLp m p hp.le (globalTestFunctionToUpperW1pLinear m p φ)),hr] with y hy hm ht
    exact hy.trans (by
      change ψ.toFun (joinTangentialNormal (y,0))*φ.1.toFun (joinTangentialNormal (y,0))=
        M (traceLp m p hp.le (globalTestFunctionToUpperW1pLinear m p φ)) y
      rw [hm,ht]
      rfl)
  have H := hM (traceLp m p hp.le U)
  change ((M.comp (traceLp m p hp.le)) U : EuclideanSpace ℝ (Fin m) → ℝ)=ᵐ[volume] _ at H
  rw [← heq] at H
  exact H

 theorem cutoffCLM_congrExponent {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {p q : ENNReal} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (h : p=q)
    (ψ : 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))),ℝ))
    (U : WkpSpaceOn n 1 p Ω) :
    WkpSpaceOn.congrExponent h n 1 Ω (cutoffCLM ψ U)=
      cutoffCLM ψ (WkpSpaceOn.congrExponent h n 1 Ω U) := by
  subst q
  rfl

 theorem halfspace_Hilbert_trace_cutoff_ae {m : ℕ}
    (ψ : 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) :
    (trace m (cutoffCLM ψ U) : EuclideanSpace ℝ (Fin m) → ℝ)
      =ᵐ[volume] fun y => ψ.toFun (joinTangentialNormal (y,0))*trace m U y := by
  obtain ⟨V,rfl⟩ := (upperW1pTwoEquivH1 m).surjective U
  have hc := cutoffCLM_congrExponent (ENNReal.ofReal_ofNat 2) ψ V
  change upperW1pTwoEquivH1 m (cutoffCLM ψ V)=cutoffCLM ψ (upperW1pTwoEquivH1 m V) at hc
  rw [← hc]
  simpa only [halfspace_Hilbert_trace_eq_finiteTwo] using
    halfspace_traceLp_cutoff_ae (2 : ℝ) (by norm_num) ψ V

end WeightedCalderon.Extension
