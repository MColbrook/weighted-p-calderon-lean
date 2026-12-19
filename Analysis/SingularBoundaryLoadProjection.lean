module
public import SingularBoundaryLiftAdmissible
public import MatrixBoundaryLiftWeak
public import SingularSourceProblem

/-! True singular source correction of a collar-supported boundary lift.
Its square-root field is paired against EVERY element of the actual
singular completion by the proved H10 reconstruction and actual closed
multiplier identity. The bounded comparison tensor is used only on the
lift support. Actual H10 load IBP then identifies the source correction
with the real Hilbert projection; no global H10-to-energy embedding,
critical-set nullity or regular-test density is assumed.
New assembly: Codex AI. Attributed real singular
completion reconstruction/source-adjoint and native weak-load proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.SingularSource
open EllipticPdes MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource WeightedCalderon.ConductivityMetric
open scoped ENNReal InnerProductSpace Sobolev ContDiff Distributions Gradient
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
variable (D : SmoothBoundedDomain (m+1)) (hp : 1<p) (hp2 : p<2)
    (c N : ℝ) (hc : 0<c) (hN : 0<N)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (ham : AEStronglyMeasurable a (domainMeasure D.carrier))
    (hγlo : ∀ᵐ x ∂domainMeasure D.carrier,c≤γ x)
    (haBound : ∀ᵐ x ∂domainMeasure D.carrier,‖a x‖≤N)
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
    (V : Set (Space (m+1)))
    (hGmatch : ∀ x ∈ (D.carrier : Set (Space (m+1))) ∩ V,∀ i j : Fin (m+1),
      G x i j=fluxDerivative p (γ x) (a x) (EuclideanSpace.single j (1 : ℝ)) i)
local notation "hγnonneg" => hγlo.mono (fun _ hx => (lt_of_lt_of_le hc hx).le)
local notation "M" => SingularCompletion.weightedGradientClosure hp γ a hγm ham hγnonneg
local notation "I" => h10Representative D hp hp2 c N hc hN γ a hγm ham hγlo haBound
local notation "R" => sourceOperator D hp hp2 c N hc hN γ a hγm ham hγlo haBound
local notation "value" => valueMap D hp hp2 c N hc hN γ a hγm ham hγlo haBound
local notation "load" => matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) G hG

 include hGmatch in
 theorem singular_boundary_lift_completion_pairing
    (φ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hφ : tsupport φ.toFun ⊆ V)
    (z : (M).toSubmodule) :
    ⟪singularBoundaryLiftField D hp2 γ a hp hγm ham hγnonneg G hG V hGmatch φ hφ,z.val⟫_ℝ=
      nativeH1MatrixEnergy (w1MatrixBase (globalSmoothTensorGraph D G hG 1))
        (compactBoundaryLift D φ) (I z).val := by
  let E : Lp (Space (m+1)) 2 (volume.restrict (D.carrier : Set (Space (m+1)))) := singularBoundaryLiftField D hp2 γ a hp hγm ham hγnonneg G hG V hGmatch φ hφ
  have hpt : (fun x => ⟪E x,z.val x⟫_ℝ) =ᵐ[domainMeasure D.carrier]
      fun x => ⟪fluxDerivative p (γ x) (a x) (wkpGradientCLM (compactBoundaryLift D φ) x),
        wkpGradientCLM (I z).val x⟫_ℝ := by
    filter_upwards [singularBoundaryLiftField_ae D hp2 γ a hp hγm ham hγnonneg G hG V hGmatch φ hφ,
      h10Representative_tensor D hp hp2 c N hc hN γ a hγm ham hγlo haBound z,hγlo]
      with x hE hI hγx
    rw [hE,← hI,tensorSqrt_inner p (γ x) hp (lt_of_lt_of_le hc hγx).le,
      fluxDerivative_symmetric,real_inner_comm]
  change ⟪E,z.val⟫_ℝ=_
  rw [L2.inner_def]
  exact (integral_congr_ae hpt).trans
    (compactBoundaryLift_native_DJ_pairing D p γ a G hG V hGmatch φ hφ (I z).val).2.symm

 include hGmatch in
 theorem singular_boundary_lift_source_pairing
    (φ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hφ : tsupport φ.toFun ⊆ V)
    (z : (M).toSubmodule) :
    ⟪singularBoundaryLiftField D hp2 γ a hp hγm ham hγnonneg G hG V hGmatch φ hφ,z.val⟫_ℝ=
      ⟪R (load φ),z⟫_ℝ := by
  rw [singular_boundary_lift_completion_pairing D hp hp2 c N hc hN γ a hγm ham hγlo haBound
    G hG V hGmatch φ hφ z,nativeH1MatrixEnergy_H10_right,native_matrix_boundary_lift_weak]
  rw [source_equation D hp hp2 c N hc hN γ a hγm ham hγlo haBound]
  change ⟪load φ,value z⟫_ℝ=_
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Real.inner_apply]

 include hGmatch in
 theorem singular_boundary_load_source_eq_starProjection
    (φ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hφ : tsupport φ.toFun ⊆ V) :
    (R (load φ)).val=(M).toSubmodule.starProjection
      (singularBoundaryLiftField D hp2 γ a hp hγm ham hγnonneg G hG V hGmatch φ hφ) := by
  let E : Lp (Space (m+1)) 2 (volume.restrict (D.carrier : Set (Space (m+1)))) := singularBoundaryLiftField D hp2 γ a hp hγm ham hγnonneg G hG V hGmatch φ hφ
  let P : (M).toSubmodule := ⟨(M).toSubmodule.starProjection E,Submodule.starProjection_apply_mem _ _⟩
  have heq : P=R (load φ) := by
    have hz : ⟪P-R (load φ),P-R (load φ)⟫_ℝ=0 := by
      rw [inner_sub_left]
      have horth : ⟪E-P.val,(P-R (load φ)).val⟫_ℝ=0 :=
        Submodule.starProjection_inner_eq_zero _ _ (P-R (load φ)).property
      rw [inner_sub_left] at horth
      have hpz : ⟪P,P-R (load φ)⟫_ℝ=⟪E,(P-R (load φ)).val⟫_ℝ :=
        (sub_eq_zero.mp horth).symm
      rw [hpz,singular_boundary_lift_source_pairing D hp hp2 c N hc hN γ a hγm ham hγlo haBound
        G hG V hGmatch φ hφ (P-R (load φ)),sub_self]
    exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp hz)
  exact congrArg Subtype.val heq.symm

 include hGmatch in
 theorem singular_boundary_lift_residual_eq_source_subtraction
    (φ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hφ : tsupport φ.toFun ⊆ V) :
    HilbertAffine.residualProjection (M)
      (singularBoundaryLiftField D hp2 γ a hp hγm ham hγnonneg G hG V hGmatch φ hφ)=
      (show Lp (Space (m+1)) 2 (volume.restrict (D.carrier : Set (Space (m+1)))) from singularBoundaryLiftField D hp2 γ a hp hγm ham hγnonneg G hG V hGmatch φ hφ)-(R (load φ)).val := by
  rw [HilbertAffine.residualProjection_formula,
    singular_boundary_load_source_eq_starProjection D hp hp2 c N hc hN γ a hγm ham hγlo haBound
      G hG V hGmatch φ hφ]

end WeightedCalderon.SingularSource
