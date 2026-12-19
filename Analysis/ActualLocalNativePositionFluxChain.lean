module
public import ActualNativePositionGradientFlux
public import ActualZeroPreservingBoundedDerivativeExtension
/-! Construct a genuine H1 position-dependent flux from LOCAL smooth
constitutive data on a compact attained joint range. The global extension
and its actual bounded derivative are constructed. The same original
constitutive value AND derivative are retained on the stated local room;
outside that room the auxiliary flux is a genuine global H1 graph.
No derivative-PDE or regularity conclusion is supplied. Codex AI;
attributed genuine paired graph, Nemytskii and compact cutoff proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

theorem exists_actual_local_native_position_flux_chain {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (B : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n))
    (O K : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    (hB : ContDiffOn ℝ ∞ B O) (hB0 : B 0 = 0)
    (X : W^{1,2}(Ω; EuclideanSpace ℝ (Fin n)))
    (W : WkpSpaceOn n 2 2 (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (S : Set (EuclideanSpace ℝ (Fin n)))
    (hRange : ∀ᵐ x ∂domainMeasure n Ω,x ∈ S →
      (X.val (baseIndex n 1) x,wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) ∈ K) :
    ∃ Q : Fin n → WkpSpaceOn n 1 2 (Ω : Set (EuclideanSpace ℝ (Fin n))),
      (∀ᵐ x ∂domainMeasure n Ω,x ∈ S → ∀ i,
        wkpBaseCoordinateCLM (Q i) x =
          B (X.val (baseIndex n 1) x,
            wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) i) ∧
      ∀ᵐ x ∂domainMeasure n Ω,x ∈ S → ∀ i k,
        wkpCoordinateCLM (singleDerivIndex n k) (Q i) x =
          fderiv ℝ B
            (X.val (baseIndex n 1) x,wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
            (X.val (singleDerivIndex n k) x,wkpGradientCLM (partialDerivCLM k W) x) i := by
  obtain ⟨Φ,C,V,hΦ,_,hΦ0,_,hBound,hV,hKV,hVO,hEq,hDEq⟩ :=
    exists_actual_zero_preserving_bounded_derivative_extension hO hK hKO hB hB0
  obtain ⟨Q,hQ,hDQ⟩ := exists_actual_native_H1_position_gradient_flux_of_H2
    Φ (hΦ.of_le (by simp)) hΦ0 C hBound X W
  refine ⟨Q,?_,?_⟩
  · filter_upwards [hQ,hRange] with x hx hr
    intro hs i
    exact (hx i).trans (congrArg (fun z : EuclideanSpace ℝ (Fin n) => z i)
      (hEq (hKV (hr hs))))
  · filter_upwards [hDQ,hRange] with x hx hr
    intro hs i k
    exact (hx i k).trans (congrArg
      (fun L : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin n) =>
        L (X.val (singleDerivIndex n k) x,wkpGradientCLM (partialDerivCLM k W) x) i)
      (hDEq (hKV (hr hs))))

end WeightedCalderon.CriticalRegularity
