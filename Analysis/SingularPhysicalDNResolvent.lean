module
public import SingularBoundaryLoadProjection
public import BoundaryLiftTraceCutoff
public import MatrixPhysicalBoundaryForm

/-! Literal singular physical DN resolvent formula on the true common
noncritical collar. Supported lifts satisfy the actual constrained
singular domain, their canonical source is the proved Hilbert projection,
and the genuine physical cutoff fixes their fractional traces. The lift
energies cancel against the actual smooth-SPD physical DN map. All load
integrability and inverse-difference signs are proved. No global upper
singular tensor, arbitrary H10 admissibility or conormal kernel identity
is assumed. New assembly by Codex AI, reusing
attributed singular completion and true physical trace/source foundations. -/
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
 theorem singular_physical_boundary_form_lift_source
    (C : ℝ) (hC : 0≤C) (hγhi : ∀ᵐ x ∂domainMeasure D.carrier,γ x≤C)
    (δ : ℝ) (hδ : 0<δ)
    (hband : ∀ x ∈ (D.carrier : Set (Space (m+1))) ∩ V,δ≤‖a x‖)
    (χ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hχV : tsupport χ.toFun ⊆ V)
    (φ ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (hφ : tsupport φ.toFun ⊆ V) (hψ : tsupport ψ.toFun ⊆ V)
    (hχφ : ∀ x ∈ tsupport φ.toFun,χ.toFun x=1)
    (hχψ : ∀ x ∈ tsupport ψ.toFun,χ.toFun x=1) :
    regularPhysicalBoundaryForm D hp hp2 C δ hC hδ γ a hγm ham hγnonneg hγhi
      χ.toFun χ.contDiff χ.hasCompactSupport
      (physicalFractionalTraceTwo D (compactBoundaryLift D φ))
      (physicalFractionalTraceTwo D (compactBoundaryLift D ψ))=
      ⟪singularBoundaryLiftField D hp2 γ a hp hγm ham hγnonneg G hG V hGmatch φ hφ,
        singularBoundaryLiftField D hp2 γ a hp hγm ham hγnonneg G hG V hGmatch ψ hψ⟫_ℝ-
        ⟪R (load φ),R (load ψ)⟫_ℝ := by
  let Eφ : Lp (Space (m+1)) 2 (volume.restrict (D.carrier : Set (Space (m+1)))) :=
    singularBoundaryLiftField D hp2 γ a hp hγm ham hγnonneg G hG V hGmatch φ hφ
  let Eψ : Lp (Space (m+1)) 2 (volume.restrict (D.carrier : Set (Space (m+1)))) :=
    singularBoundaryLiftField D hp2 γ a hp hγm ham hγnonneg G hG V hGmatch ψ hψ
  have hwindow : ∀ᵐ x ∂domainMeasure D.carrier,x ∈ tsupport χ.toFun → δ≤‖a x‖ := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx hs
    exact hband x ⟨hx,hχV hs⟩
  have htraceφ : physicalTraceTwo D (compactBoundaryLift D φ)=
      physicalBoundaryValueTwo D (physicalBoundaryCutoff D χ.toFun χ.contDiff χ.hasCompactSupport
        (physicalFractionalTraceTwo D (compactBoundaryLift D φ))) := by
    rw [physicalBoundaryCutoff_fractional_lift_eq_self D _ _ _ φ hχφ]
    exact (physicalBoundaryValueTwo_fractionalTraceTwo D _).symm
  have htraceψ : physicalTraceTwo D (compactBoundaryLift D ψ)=
      physicalBoundaryValueTwo D (physicalBoundaryCutoff D χ.toFun χ.contDiff χ.hasCompactSupport
        (physicalFractionalTraceTwo D (compactBoundaryLift D ψ))) := by
    rw [physicalBoundaryCutoff_fractional_lift_eq_self D _ _ _ ψ hχψ]
    exact (physicalBoundaryValueTwo_fractionalTraceTwo D _).symm
  have hform := regularPhysicalBoundaryForm_extension_ae D hp hp2 C δ hC hδ γ a hγm ham hγnonneg hγhi
    χ.toFun χ.contDiff χ.hasCompactSupport hwindow
    (physicalFractionalTraceTwo D (compactBoundaryLift D φ))
    (physicalFractionalTraceTwo D (compactBoundaryLift D ψ))
    (compactBoundaryLift D φ) (compactBoundaryLift D ψ) htraceφ htraceψ
    (compactBoundaryLift_singular_admissible D hp2 γ a G hG V hGmatch δ hδ hband φ hφ)
    (compactBoundaryLift_singular_admissible D hp2 γ a G hG V hGmatch δ hδ hband ψ hψ)
  change _=⟪HilbertAffine.residualProjection (M) Eφ,Eψ⟫_ℝ at hform
  rw [singular_boundary_lift_residual_eq_source_subtraction D hp hp2 c N hc hN γ a hγm ham hγlo haBound
    G hG V hGmatch φ hφ,inner_sub_left] at hform
  have horth : ⟪Eψ-(R (load ψ)).val,(R (load φ)).val⟫_ℝ=0 := by
    rw [singular_boundary_load_source_eq_starProjection D hp hp2 c N hc hN γ a hγm ham hγlo haBound
      G hG V hGmatch ψ hψ]
    exact Submodule.starProjection_inner_eq_zero _ _ (R (load φ)).property
  rw [inner_sub_left] at horth
  have hcross : ⟪(R (load φ)).val,Eψ⟫_ℝ=⟪R (load φ),R (load ψ)⟫_ℝ :=
    (real_inner_comm _ _).trans ((sub_eq_zero.mp horth).trans (real_inner_comm _ _))
  exact hform.trans (congrArg (fun t : ℝ => ⟪Eφ,Eψ⟫_ℝ-t) hcross)

 include hGmatch in
 theorem singular_physical_DN_resolvent_identity
    {α : ℝ} (hA : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) α)
    (C : ℝ) (hC : 0≤C) (hγhi : ∀ᵐ x ∂domainMeasure D.carrier,γ x≤C)
    (δ : ℝ) (hδ : 0<δ)
    (hband : ∀ x ∈ (D.carrier : Set (Space (m+1))) ∩ V,δ≤‖a x‖)
    (χ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hχV : tsupport χ.toFun ⊆ V)
    (φ ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (hφ : tsupport φ.toFun ⊆ V) (hψ : tsupport ψ.toFun ⊆ V)
    (hχφ : ∀ x ∈ tsupport φ.toFun,χ.toFun x=1)
    (hχψ : ∀ x ∈ tsupport ψ.toFun,χ.toFun x=1) :
    let S := matrixDirichletSource (Nat.zero_lt_succ m) D.bounded
      (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) hA
    Integrable (fun x => load φ x*(value (R (load ψ)) x-baseCoordCLM (S (load ψ)) x)) (domainMeasure D.carrier) ∧
      regularPhysicalBoundaryForm D hp hp2 C δ hC hδ γ a hγm ham hγnonneg hγhi
        χ.toFun χ.contDiff χ.hasCompactSupport
        (physicalFractionalTraceTwo D (compactBoundaryLift D φ))
        (physicalFractionalTraceTwo D (compactBoundaryLift D ψ))-
        matrixPhysicalBoundaryForm D (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) hA
          (physicalFractionalTraceTwo D (compactBoundaryLift D φ))
          (physicalFractionalTraceTwo D (compactBoundaryLift D ψ))=
        -(∫ x,load φ x*(value (R (load ψ)) x-baseCoordCLM (S (load ψ)) x) ∂domainMeasure D.carrier) := by
  let S := matrixDirichletSource (Nat.zero_lt_succ m) D.bounded
    (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) hA
  let Eφ := singularBoundaryLiftField D hp2 γ a hp hγm ham hγnonneg G hG V hGmatch φ hφ
  let Eψ := singularBoundaryLiftField D hp2 γ a hp hγm ham hγnonneg G hG V hGmatch ψ hψ
  have hQ := singular_physical_boundary_form_lift_source D hp hp2 c N hc hN γ a hγm ham hγlo haBound
    G hG V hGmatch C hC hγhi δ hδ hband χ hχV φ ψ hφ hψ hχφ hχψ
  have hB : ⟪Eφ,Eψ⟫_ℝ=nativeH1MatrixEnergy (w1MatrixBase (globalSmoothTensorGraph D G hG 1))
      (compactBoundaryLift D φ) (compactBoundaryLift D ψ) := by
    rw [L2.inner_def]
    have heq : (fun x => ⟪Eφ x,Eψ x⟫_ℝ) =ᵐ[domainMeasure D.carrier]
        fun x => ⟪fluxDerivative p (γ x) (a x) (wkpGradientCLM (compactBoundaryLift D φ) x),
          wkpGradientCLM (compactBoundaryLift D ψ) x⟫_ℝ := by
      filter_upwards [singularBoundaryLiftField_ae D hp2 γ a hp hγm ham hγnonneg G hG V hGmatch φ hφ,
        singularBoundaryLiftField_ae D hp2 γ a hp hγm ham hγnonneg G hG V hGmatch ψ hψ,hγlo]
        with x hx hy hγx
      rw [hx,hy,tensorSqrt_inner p (γ x) hp (lt_of_lt_of_le hc hγx).le,
        fluxDerivative_symmetric,real_inner_comm]
    exact (integral_congr_ae heq).trans
      (compactBoundaryLift_native_DJ_pairing D p γ a G hG V hGmatch φ hφ (compactBoundaryLift D ψ)).2.symm
  have hT := source_equation D hp hp2 c N hc hN γ a hγm ham hγlo haBound (load φ) (R (load ψ))
  have hTi := source_product_integrable D hp hp2 c N hc hN γ a hγm ham hγlo haBound (load φ) (R (load ψ))
  have hSi : Integrable (fun x => load φ x*baseCoordCLM (S (load ψ)) x) (domainMeasure D.carrier) :=
    (L2.integrable_inner (𝕜 := ℝ) (load φ) (baseCoordCLM (S (load ψ)))).congr
      (Filter.Eventually.of_forall (fun x => by simp only [Real.inner_apply]))
  have hSinner : ⟪load φ,baseCoordCLM (S (load ψ))⟫_ℝ=
      ∫ x,load φ x*baseCoordCLM (S (load ψ)) x ∂domainMeasure D.carrier := by
    rw [L2.inner_def]
    exact integral_congr_ae (Filter.Eventually.of_forall (fun x => by simp only [Real.inner_apply]))
  refine ⟨(hTi.sub hSi).congr ?_,?_⟩
  · exact Filter.Eventually.of_forall (fun x => by
      change load φ x*value (R (load ψ)) x-load φ x*baseCoordCLM (S (load ψ)) x=
        load φ x*(value (R (load ψ)) x-baseCoordCLM (S (load ψ)) x)
      ring)
  · have hsub : (∫ x,load φ x*(value (R (load ψ)) x-baseCoordCLM (S (load ψ)) x) ∂domainMeasure D.carrier)=
        (∫ x,load φ x*value (R (load ψ)) x ∂domainMeasure D.carrier)-
          ∫ x,load φ x*baseCoordCLM (S (load ψ)) x ∂domainMeasure D.carrier := by
      simp only [mul_sub]
      exact integral_sub hTi hSi
    rw [hQ,hB,matrixPhysicalBoundaryForm_compact_lifts,matrixBoundaryDirichletState_energy,hT,hSinner,hsub]
    ring

end WeightedCalderon.SingularSource
