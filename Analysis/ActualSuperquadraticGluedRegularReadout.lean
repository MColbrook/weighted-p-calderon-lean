module
public import ActualSuperquadraticCompactRegularReadout
public import PhysicalRegularInteriorReadout
public import SobolevCutoffLocality
/-! A constructed compact gluing field has the SAME genuine local observation
on EVERY regular interior subroom of its actual cutoff plateau, for ANY other
genuine on-test readout J. Dense actual tests prove exact H1 restriction
equality. The actual T base identity and native base injectivity recover the
whole H1 graph; cutoff locality fixes the physical Hilbert lift. No global
interior PDE or arbitrary fixed-cutoff inverse is promoted.
Codex AI; attributed native graph restriction/base uniqueness, actual
dense completion tests and real compact-multiplier locality are reused. The
explicit graph/base inputs here are precisely outputs of the genuine compact
interface factory; they are discharged there, not asserted as final results. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open Set MeasureTheory Filter TopologicalSpace
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.SuperquadraticSource
open scoped ENNReal Sobolev ContDiff
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
variable (D : SmoothBoundedDomain (m+1)) (hp : 2<p)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
local notation "X" => Space (m+1)
local notation "b" => actualContinuousSourceBounds D p γ a hγ ha
local notation "M" => actualSuperquadraticInteriorSpace D hp γ a hγ ha
local notation "e" => testEmbedding D (b).upper hp (b).upper_nonneg γ a
  (b).weight_measurable (b).weight_nonneg (b).weight_upper (b).field_memLp

theorem actual_superquadratic_H1_readout_restrict
    (V : Set X) (hV : IsOpen V) (Q : Opens X) (hQV : (Q : Set X)⊆V)
    (I : (M).toSubmodule →L[ℝ] HkSpaceOn (m+1) 1 V)
    (J : (M).toSubmodule →L[ℝ] HkSpaceOn (m+1) 1 (Q : Set X))
    (hi : ∀ φ : SmoothTest D.carrier,I (e φ)=testRestriction D V hV φ)
    (hj : ∀ φ : SmoothTest D.carrier,J (e φ)=testRestriction D (Q : Set X) Q.isOpen φ)
    (z : (M).toSubmodule) :
    restrictCLM Q.isOpen.measurableSet hQV (I z)=J z := by
  have hDense := testEmbedding_denseRange D (b).upper hp (b).upper_nonneg γ a
    (b).weight_measurable (b).weight_nonneg (b).weight_upper (b).field_memLp
  have hEq : (fun z : (M).toSubmodule =>
      restrictCLM Q.isOpen.measurableSet hQV (I z)) =
      (fun z : (M).toSubmodule => J z) := by
    apply hDense.equalizer
      ((restrictCLM Q.isOpen.measurableSet hQV).continuous.comp I.continuous) J.continuous
    funext φ
    simp only [Function.comp_apply]
    rw [hi,testRestriction_restrict D V (Q : Set X) hV Q.isOpen hQV,hj]
  exact congrFun hEq z

theorem actual_superquadratic_glued_regular_readout
    (O : Opens X) [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set X)]
    (S : Set X) (V : Set X) (hV : IsOpen V)
    (I : (M).toSubmodule →L[ℝ] HkSpaceOn (m+1) 1 V)
    (hi : ∀ φ : SmoothTest D.carrier,I (e φ)=testRestriction D V hV φ)
    (χ : X → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (W : Set X) (hWV : W⊆V) (hone : EqOn χ (fun _ => 1) W)
    (T : (M).toSubmodule →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set X))
    (hTbase : ∀ z : (M).toSubmodule,
      (wkpBaseCoordinateCLM (T z).val : X → ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set X)]
          fun x => χ x*wkpBaseCoordinateCLM (I z) x)
    (G : (partialDirichletH1 O S×(M).toSubmodule) →L[ℝ]
      HkSpaceOn (m+1) 1 (univ : Set X))
    (hInterior : ∀ (u : partialDirichletH1 O S) (z : (M).toSubmodule),
      restrictCLM D.carrier.isOpen.measurableSet (subset_univ (D.carrier : Set X))
        (G (u,z)) =
      compactScalarSobolevMultiplier D.carrier 2 χ hχ hχc
        (physicalHilbertLifting D (exteriorInnerTrace D O S u))+(T z).val)
    (Q : Opens X) (hQD : (Q : Set X)⊆D.carrier) (hQW : (Q : Set X)⊆W)
    (J : (M).toSubmodule →L[ℝ] HkSpaceOn (m+1) 1 (Q : Set X))
    (hj : ∀ φ : SmoothTest D.carrier,J (e φ)=testRestriction D (Q : Set X) Q.isOpen φ)
    (u : partialDirichletH1 O S) (z : (M).toSubmodule) :
    restrictCLM Q.isOpen.measurableSet (subset_univ (Q : Set X)) (G (u,z)) =
      physicalRegularInteriorPairReadout D O Q S hQD (M).toSubmodule J (u,z) := by
  have hQV : (Q : Set X)⊆V := hQW.trans hWV
  have hIJ := actual_superquadratic_H1_readout_restrict D hp γ a hγ ha V hV Q hQV I J hi hj z
  have hTQ : restrictCLM Q.isOpen.measurableSet hQD (T z).val=J z := by
    apply wkpBaseCoordinateCLM_injective Q.isOpen
    apply Lp.ext
    have hLeft := restrictCLM_apply_ae Q.isOpen.measurableSet hQD (T z).val
      (baseIndex (m+1) 1)
    have hBase := ae_restrict_of_ae_restrict_of_subset hQD (hTbase z)
    have hRight := restrictCLM_apply_ae Q.isOpen.measurableSet hQV (I z)
      (baseIndex (m+1) 1)
    rw [hIJ] at hRight
    have hmem := ae_restrict_mem (μ := (volume : Measure X)) Q.isOpen.measurableSet
    filter_upwards [hLeft,hBase,hRight,hmem] with x hl hb hr hx
    simp only [wkpBaseCoordinateCLM_apply,wkpCoordinateCLM_apply] at hl hb hr ⊢
    rw [hone (hQW hx),one_mul] at hb
    exact hl.trans (hb.trans hr.symm)
  have hTrans :
      restrictCLM Q.isOpen.measurableSet (subset_univ (Q : Set X)) (G (u,z)) =
      restrictCLM Q.isOpen.measurableSet hQD
        (restrictCLM D.carrier.isOpen.measurableSet
          (subset_univ (D.carrier : Set X)) (G (u,z))) := by
    apply wkpBaseCoordinateCLM_injective Q.isOpen
    apply Lp.ext
    have hDirect := restrictCLM_apply_ae Q.isOpen.measurableSet
      (subset_univ (Q : Set X)) (G (u,z)) (baseIndex (m+1) 1)
    have hOriginal := ae_restrict_of_ae_restrict_of_subset hQD
      (restrictCLM_apply_ae D.carrier.isOpen.measurableSet
        (subset_univ (D.carrier : Set X)) (G (u,z)) (baseIndex (m+1) 1))
    have hNested := restrictCLM_apply_ae Q.isOpen.measurableSet hQD
      (restrictCLM D.carrier.isOpen.measurableSet
        (subset_univ (D.carrier : Set X)) (G (u,z))) (baseIndex (m+1) 1)
    filter_upwards [hDirect,hOriginal,hNested] with x hd ho hn
    exact hd.trans (ho.symm.trans hn.symm)
  rw [physicalRegularInteriorPairReadout_apply,hTrans,hInterior,map_add,
    restrict_scalarMultiplier_eq D.carrier Q hQD χ hχ hχc (hone.mono hQW),hTQ]

end WeightedCalderon.PhysicalExterior
