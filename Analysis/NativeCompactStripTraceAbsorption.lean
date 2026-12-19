module

public import NativeTailTraceAbsorption
public import NativeCompactLowerStripSupport

/-! Quarter absorption for the literal actual compact lower strip.
The measured set, its finite measure, true height k-lo and all vanishing
support rows are DERIVED from the genuine native clamp values/weak rows.
No finite-set, tail-height, support, trace or energy bound certificate is
supplied. Only literal actual strip coordinates enter; the raw source
constructor proves them. No whole-ball measure error is introduced.
Codex AI; attributed actual native compact-set and
completed trace/Young proofs.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal NNReal Sobolev Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option backward.isDefEq.respectTransparency false

theorem native_halfspace_compact_strip_trace_quarter_absorption {m : ℕ}
    (N T : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (η χ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (lo k : ℝ) (hlok : lo ≤ k)
    (α σ CP CR K : ℝ) (hα : 0 < α) (hσ : 0 < σ)
    (hCP : 0 ≤ CP) (hCR : 0 ≤ CR) (hK : 0 ≤ K)
    (hη : ∀ x,|η.toFun x| ≤ 1) (hχ : ∀ x,|χ.toFun x| ≤ 1)
    (hχ1 : ∀ x,η.toFun x ≠ 0 → χ.toFun x=1)
    (hDη : ∀ x,|PDE.partialDeriv (Fin.last m) η.toFun x| ≤ K)

    (hT : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ tsupport η.toFun →
      wkpBaseCoordinateCLM T x=k-min (max (wkpBaseCoordinateCLM N x) lo) k)
    (hDT : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),η.toFun x ≠ 0 → ∀ i,
      wkpCoordinateCLM (singleDerivIndex (m+1) i) T x=
        if lo ≤ wkpBaseCoordinateCLM N x ∧ wkpBaseCoordinateCLM N x < k then
          -wkpCoordinateCLM (singleDerivIndex (m+1) i) N x else 0) :
    let E := nativeCompactLowerSet N k η
    let μ0 := domainMeasure (m+1) (HalfSpace.upper (m+1))
    let q : DerivLp (m+1) ∞ (HalfSpace.upper (m+1)) := testFunctionLpTop η
    let V := globalTestFunctionToUpperH1Linear m ⟨η,subset_univ _⟩
    let V2 := globalTestFunctionToUpperH1Linear m ⟨squaredCutoff η,subset_univ _⟩;
    (m : ℝ)*(CR*⟪trace m T,trace m V2⟫_ℝ+2*CP*K*⟪trace m T,trace m V⟫_ℝ) ≤
      (α*σ)/4*(∑ i,‖q • wkpCoordinateCLM (singleDerivIndex (m+1) i) T‖^2)+
        ((m : ℝ)*(CR+2*CP*K))^2*μ0.real E/(α*σ)+
          2*(m : ℝ)*(k-lo)*K*(CR+CP*K)*μ0.real E := by

  let E := nativeCompactLowerSet N k η
  obtain ⟨hE,hμE⟩ := nativeCompactLowerSet_measurable_finite N k η
  obtain ⟨hCap,hZero,hDZero⟩ := native_compact_lower_strip_height_support N T lo k hlok η hT hDT
  exact native_halfspace_tail_trace_quarter_absorption T η χ E hE hμE
    α σ CP CR (k-lo) K hα hσ hCP hCR (sub_nonneg.mpr hlok) hK hη hχ hχ1 hDη
    (hCap.mono (fun x hx h => (hx h).2)) hZero
    (hDZero.mono (fun x hx h hE => hx h hE (Fin.last m)))

end WeightedCalderon.CriticalRegularity
