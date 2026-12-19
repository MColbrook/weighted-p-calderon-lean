module

public import NativeLowerTailTraceMeasure
public import NormalTailYoungAlgebra

/-! Actual completed tail moments admit true quarter-energy absorption.
The trace bounds are DERIVED from genuine H1/compact graphs, local
finite-set support and actual tail height. Their weighted normal row is
bounded by the real finite Hilbert gradient tuple. The exact real Young
inequality then gives quarter of the literal norm-square principal budget.
No trace-moment, gradient norm, numerical energy or recurrence certificate
is assumed. Original source constitutive constants can be substituted
without changing the actual measure or the actual coefficient scale.
Codex AI; attributed native trace and real Young calculus.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal NNReal Sobolev Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option backward.isDefEq.respectTransparency false

theorem native_halfspace_tail_trace_quarter_absorption {m : ℕ}
    (T : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (η χ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (E : Set (EuclideanSpace ℝ (Fin (m+1)))) (hE : MeasurableSet E)
    (hμE : domainMeasure (m+1) (HalfSpace.upper (m+1)) E ≠ (⊤ : ENNReal))
    (α σ CP CR H K : ℝ) (hα : 0 < α) (hσ : 0 < σ)
    (hCP : 0 ≤ CP) (hCR : 0 ≤ CR) (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hη : ∀ x,|η.toFun x| ≤ 1) (hχ : ∀ x,|χ.toFun x| ≤ 1)
    (hχ1 : ∀ x,η.toFun x ≠ 0 → χ.toFun x=1)
    (hDη : ∀ x,|PDE.partialDeriv (Fin.last m) η.toFun x| ≤ K)
    (hTcap : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x ∈ E → |wkpBaseCoordinateCLM T x| ≤ H)
    (hTzero : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x ∈ tsupport η.toFun → x ∉ E → wkpBaseCoordinateCLM T x=0)
    (hDTzero : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      η.toFun x ≠ 0 → x ∉ E →
        wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) T x=0) :
    let μ0 := domainMeasure (m+1) (HalfSpace.upper (m+1))
    let q : DerivLp (m+1) ∞ (HalfSpace.upper (m+1)) := testFunctionLpTop η
    let V := globalTestFunctionToUpperH1Linear m ⟨η,subset_univ _⟩
    let V2 := globalTestFunctionToUpperH1Linear m ⟨squaredCutoff η,subset_univ _⟩;
    (m : ℝ)*(CR*⟪trace m T,trace m V2⟫_ℝ+2*CP*K*⟪trace m T,trace m V⟫_ℝ) ≤
      (α*σ)/4*(∑ i,‖q • wkpCoordinateCLM (singleDerivIndex (m+1) i) T‖^2)+
        ((m : ℝ)*(CR+2*CP*K))^2*μ0.real E/(α*σ)+
          2*(m : ℝ)*H*K*(CR+CP*K)*μ0.real E := by
  let μ0 := domainMeasure (m+1) (HalfSpace.upper (m+1))
  let q : DerivLp (m+1) ∞ (HalfSpace.upper (m+1)) := testFunctionLpTop η
  let G : PiLp 2 (fun _ : Fin (m+1) => DerivLp (m+1) 2 (HalfSpace.upper (m+1))) :=
    WithLp.toLp 2 (fun i => q • wkpCoordinateCLM (singleDerivIndex (m+1) i) T)
  have hGn : ‖q • wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) T‖ ≤ ‖G‖ :=
    PiLp.norm_apply_le G (Fin.last m)
  have hGs : (∑ i,‖q • wkpCoordinateCLM (singleDerivIndex (m+1) i) T‖^2)=‖G‖^2 :=
    (PiLp.norm_sq_eq_of_L2 _ G).symm
  have hMom := native_halfspace_lower_tail_trace_moments_finite_measure T η χ E hE hμE
    H K hH hK hη hχ hχ1 hDη hTcap hTzero hDTzero
  dsimp only at hMom ⊢
  have hM1 : ⟪trace m T,trace m (globalTestFunctionToUpperH1Linear m ⟨η,subset_univ _⟩)⟫_ℝ ≤
      Real.sqrt (μ0.real E)*‖G‖+H*K*μ0.real E := by
    have hh := (le_abs_self _).trans hMom.1
    have hm := mul_le_mul_of_nonneg_left hGn (Real.sqrt_nonneg (μ0.real E))
    exact hh.trans (by linarith only [hm])
  have hM2 : ⟪trace m T,trace m
      (globalTestFunctionToUpperH1Linear m ⟨squaredCutoff η,subset_univ _⟩)⟫_ℝ ≤
      Real.sqrt (μ0.real E)*‖G‖+2*H*K*μ0.real E := by
    have hh := (le_abs_self _).trans hMom.2
    have hm := mul_le_mul_of_nonneg_left hGn (Real.sqrt_nonneg (μ0.real E))
    exact hh.trans (by linarith only [hm])
  rw [hGs]
  exact normal_reference_tail_quarter_absorption α σ (m : ℝ) CP CR K H (μ0.real E) ‖G‖
    _ _ hα hσ (by positivity) hCP hCR hK hH measureReal_nonneg hM1 hM2

end WeightedCalderon.CriticalRegularity
