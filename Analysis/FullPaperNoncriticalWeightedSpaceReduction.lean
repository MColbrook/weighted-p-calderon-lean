module
public import production_contract_full.NoncriticalBoundaryReductionStatements
public import FullPaperSuperquadraticWeightedGradientSourceBridge
public import FullPaperSingularWeightedGradientSourceBridge
public import FullPaperRawH01SourceBridge
public import UniformSingularClosure
public import CompactBackgroundBounds
/-! Literal M and V reductions under actual continuous noncritical data.
The coercive tensor-gradient closed-range theorem is reused, and every
raw H01 representative is retained. No range or realization is assumed.
Codex AI; attributed uniform closure and full weak-graph proofs reused. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon Set MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped ENNReal Sobolev InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

theorem noncritical_Hilbert_reduction {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (p : ℝ) (hp : 1<p)
    (gamma : Space (m+1)→ℝ) (a : Space (m+1)→Space (m+1))
    (hgamma : SmoothPositiveWeight D.carrier gamma)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (hNon : ∀ x∈closure (D.carrier : Set (Space (m+1))),a x≠0) :
    HasNoncriticalHilbertReduction D p gamma a := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by
    rw [←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp.le⟩
  let Ds := toSourceDomain D
  have hg := (smoothWeight_iff_source D.carrier gamma).mp hgamma
  obtain ⟨c,C,delta,N,hc,hC,hdelta,hN,hgm,ham,hLo,hHi,haLo,haHi⟩ :=
    exists_uniform_nondegenerate_background_bounds Ds gamma a hg ha hNon
  have hnonneg := hLo.mono (fun _ hx => (lt_of_lt_of_le hc hx).le)
  constructor
  · intro hp2 z
    have haLp := continuousOn_closure_gradient_memLp Ds a ha (ENNReal.ofReal p)
    have hSpace := weightedGradientSpace_eq_superquadratic_source
      D.carrier C hp2 hC gamma a hgm hnonneg hHi haLp
    rw [superquadratic_weightedClosure_eq_H10_range Ds hp c C delta N
      hc hC hdelta hN gamma a hgm ham hLo hHi haLo haHi hp2 haLp] at hSpace
    rw [hSpace]
    let T := uniformTensorSqrtLpTwo p c C delta N hp hc hC hdelta hN
      gamma a hgm ham hLo hHi haLo haHi
    let G := hilbertWeightedZeroGradient Ds T
    change (∃ W : H¹₀((D.carrier : Set (Space (m+1)))),G W=z) ↔ _
    constructor
    · rintro ⟨W,hW⟩
      let U : H01 D.carrier := ofNativeH01 W
      refine ⟨U,?_⟩
      have hGrad : h01Gradient U =ᵐ[domainMeasure D.carrier]
          (wkpGradientCLM W.val : Space (m+1)→Space (m+1)) := by
        simpa only [U,h01Gradient,ofNativeH01,toNative_ofNative_Hk,domainMeasure] using
          h1Gradient_eq_native_ae (ofNativeHk W.val)
      have ht := coeFn_uniformTensorSqrtLpTwo p c C delta N hp hc hC hdelta hN
        gamma a hgm ham hLo hHi haLo haHi (wkpGradientCLM W.val)
      rw [←hW]
      filter_upwards [ht,hGrad] with x htx hgx
      change T (wkpGradientCLM W.val) x=_
      rw [htx,tensorSqrt_apply]
      rw [hgx]
      rfl
    · rintro ⟨U,hU⟩
      refine ⟨toNativeH01 U,?_⟩
      apply Lp.ext
      have ht := coeFn_uniformTensorSqrtLpTwo p c C delta N hp hc hC hdelta hN
        gamma a hgm ham hLo hHi haLo haHi (wkpGradientCLM (toNativeH01 U).val)
      have hgU := h1Gradient_eq_native_ae U.val
      filter_upwards [ht,hgU,hU] with x htx hgx hux
      change T (wkpGradientCLM (toNativeH01 U).val) x=z x
      rw [htx,tensorSqrt_apply]
      change h01Gradient U x=wkpGradientCLM (toNativeH01 U).val x at hgx
      exact (congrArg (fun v => tensorSqrtAction p (gamma x) (a x) v) hgx).symm.trans hux.symm
  · intro hp2 w h
    simp only [IsWeightedCorrection,if_pos hp2]
    constructor
    · exact fun h => ⟨h.1,h.2.1⟩
    · rintro ⟨hM,hz⟩
      obtain ⟨U,⟨_hbase,hgrad⟩,_hUnique⟩ :=
        exists_unique_H01_of_memW12_hasZeroTrace D.carrier w h hM hz
      have hgU := h1Gradient_eq_native_ae U.val
      have hNativeGrad : (wkpGradientCLM (toNativeH01 U).val :
          Space (m+1)→Space (m+1)) =ᵐ[domainMeasure D.carrier] h :=
        hgU.symm.trans hgrad
      obtain ⟨hCritN,hEnergyN⟩ := uniform_H10_finite_energy Ds hp c C delta N
        hc hC hdelta hN gamma a hgm ham hLo hHi haLo haHi (toNativeH01 U)
      have hCrit : ∀ᵐ x∂domainMeasure D.carrier,a x=0 → h x=0 := by
        filter_upwards [hCritN,hNativeGrad] with x hc hx hax
        exact hx.symm.trans (hc hax)
      have hEnergy : Integrable (fun x => ⟪h x,
          fluxDerivative p (gamma x) (a x) (h x)⟫_ℝ) (domainMeasure D.carrier) := by
        apply hEnergyN.congr
        filter_upwards [hNativeGrad] with x hx
        exact congrArg (fun v : Space (m+1) =>
          ⟪v,WeightedCalderon.fluxDerivative p (gamma x) (a x) v⟫_ℝ) hx
      exact ⟨hM,hz,hCrit,(weighted_energy_integrable_iff_tensor
        (domainMeasure D.carrier) p hp gamma a h hgm ham
        hM.gradient_memLp.aestronglyMeasurable hnonneg hCrit).mpr hEnergy⟩

end PalomarPaper
end
