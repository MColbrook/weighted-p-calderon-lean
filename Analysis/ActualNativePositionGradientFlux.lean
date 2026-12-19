module
public import NativeL2Linearization
public import ActualNativePairedVectorGraph
/-! Actual native H1 chain rule for a position-dependent flux of an H2 state.
The position field and weak gradient are paired as ONE genuine Banach-valued
Sobolev graph before applying the pinned PDEAtlas Nemytskii theorem. Both
position and state derivative terms are retained in the actual Frechet
derivative; no derivative of the PDE unknown is assumed beyond H2.
Constitutive C1/bounded-Jacobian inputs only. PDEAtlas Team Apache-2.0
NativeL2Linearization actual gradient assembly reused with attribution;
new paired position-dependent assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

theorem exists_actual_native_H1_position_gradient_flux_of_H2 {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (Φ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n))
    (hΦ : ContDiff ℝ 1 Φ) (hZero : Φ 0 = 0) (C : ℝ≥0)
    (hBound : ∀ z,‖fderiv ℝ Φ z‖ ≤ C)
    (X : W^{1,2}(Ω; EuclideanSpace ℝ (Fin n)))
    (W : WkpSpaceOn n 2 2 (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ Q : Fin n → WkpSpaceOn n 1 2 (Ω : Set (EuclideanSpace ℝ (Fin n))),
      (∀ᵐ x ∂domainMeasure n Ω,∀ i,
        wkpBaseCoordinateCLM (Q i) x =
          Φ (X.val (baseIndex n 1) x,
            wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) i) ∧
      ∀ᵐ x ∂domainMeasure n Ω,∀ i k,
        wkpCoordinateCLM (singleDerivIndex n k) (Q i) x =
          fderiv ℝ Φ
            (X.val (baseIndex n 1) x,wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
            (X.val (singleDerivIndex n k) x,wkpGradientCLM (partialDerivCLM k W) x) i := by
  have hOmegaOpen : IsOpen (Ω : Set (ℝ^n)) := Ω.isOpen
  let D : TopologicalSpace.Opens (ℝ^n) := ⟨Ω, hOmegaOpen⟩
  let P : W^{1,2}(D; ℝ^n) := VectorValued.ofComponentsCLM (h2FirstDerivativeFamily W)
  let u := lowerOrderCLM (by omega : 1 ≤ 2) W
  have hP : (P.val (baseIndex n 1) : ℝ^n → ℝ^n) =ᵐ[domainMeasure n Ω] ∇ u := by
    filter_upwards [VectorValued.ofComponentsCLM_coordinate_ae
      (Ω := D) (h2FirstDerivativeFamily W) (baseIndex n 1),
      wkpGradientCLM_apply_ae u] with x hx hu
    rw [hx]
    exact PiLp.ext fun j ↦
      (congrArg (fun q : DerivLp n 2 Ω ↦ q x) (h2FirstDerivativeFamily_base W j)).trans
        (hu j).symm
  have hPd (k : Fin n) :
      (P.val (singleDerivIndex n k) : ℝ^n → ℝ^n) =ᵐ[domainMeasure n Ω]
        ∇ (∂[k] W) := by
    filter_upwards [VectorValued.ofComponentsCLM_coordinate_ae
      (Ω := D) (h2FirstDerivativeFamily W) (singleDerivIndex n k),
      wkpGradientCLM_apply_ae (∂[k] W)] with x hx hk
    rw [hx]
    apply PiLp.ext
    intro j
    rw [hk j]
    change W.val (derivativeWordIndex [j] _ (singleDerivIndex n k)) x =
      W.val (derivativeWordIndex [k] _ (singleDerivIndex n j)) x
    rw [derivativeWordIndex_singleDerivIndex_comm (n := n) (m := 2) j k (by norm_num)]
  obtain ⟨Z,hZ⟩ := exists_actual_native_paired_vector_graph X P
  have hZBase : (Z.val (baseIndex n 1) : ℝ^n → ℝ^n × ℝ^n)
      =ᵐ[domainMeasure n Ω] fun x => (X.val (baseIndex n 1) x,wkpGradientCLM u x) := by
    filter_upwards [hZ (baseIndex n 1),hP] with x hx hy
    rw [hx,hy]
  have hZD (k : Fin n) : (Z.val (singleDerivIndex n k) : ℝ^n → ℝ^n × ℝ^n)
      =ᵐ[domainMeasure n Ω] fun x => (X.val (singleDerivIndex n k) x,wkpGradientCLM (partialDerivCLM k W) x) := by
    filter_upwards [hZ (singleDerivIndex n k),hPd k] with x hx hy
    rw [hx,hy]
  let R := VectorValued.composition hΦ hZero hBound Z
  let Q (i : Fin n) : WkpSpaceOn n 1 2 (Ω : Set (ℝ^n)) := VectorValued.componentCLM i R
  refine ⟨Q,?_,?_⟩
  · have hQ := ae_all_iff.mpr fun i =>
      VectorValued.componentCLM_apply_ae i R (baseIndex n 1)
    filter_upwards [hQ,VectorValued.composition_base_ae hΦ hZero hBound Z,hZBase]
      with x hx hR hZx
    intro i
    exact (hx i).trans (congrArg (fun z : ℝ^n => z i) (hR.trans (congrArg Φ hZx)))
  · have hQ := ae_all_iff.mpr fun i => ae_all_iff.mpr fun k =>
      VectorValued.componentCLM_apply_ae i R (singleDerivIndex n k)
    have hR := ae_all_iff.mpr fun k => VectorValued.composition_derivative_ae hΦ hZero hBound Z k
    filter_upwards [hQ,hR,hZBase,ae_all_iff.mpr hZD] with x hx hRx hZx hZdx
    intro i k
    exact (hx i k).trans (congrArg (fun z : ℝ^n => z i)
      ((hRx k).trans (by rw [hZx,hZdx k])))

end WeightedCalderon.CriticalRegularity
