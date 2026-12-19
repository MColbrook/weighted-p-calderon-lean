module
public import ActualFlatLinearBoundaryGradient
public import ActualFlatLinearBoundaryGradientOfBound
import Mathlib.Tactic
/-! The actual original flat local Dirichlet PDE gives a weak-gradient representative Holder on the true closed halfball with the SAME prescribed coefficient exponent. The preliminary gradient bound is DERIVED from the already proved first gain and actual continuous AE reading, then the full mean-square/trace argument upgrades the exponent. No gradient, boundary trace, local Holder or regularity certificate is assumed. Attributed Mathlib/PDEAtlas and separately reviewed actual first-gain/Campanato/trace proofs reused. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace
open scoped ENNReal NNReal Sobolev InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩

theorem exists_actual_flat_linear_closed_gradient_same_exponent
    {q : ℝ≥0∞} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < m+1 then Inequalities.pStar (m+1) 2 else 4 : ℝ≥0))
    (P0 : EuclideanSpace ℝ (Fin (m+1))) (hP0 : P0 ∈ HalfSpace.boundary (m+1))
    {R α Λ : ℝ} (hR : 0 < R) (hα : 0 < α) (hΛ : 0 ≤ Λ)
    {K M γ : ℝ≥0} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (A : Fin (m+1) → Fin (m+1) → EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hA : ∀ i j,HolderOnWith K γ (A i j) (nativeClosedUpperBall P0 (4*R)))
    (hPos : ∀ y ∈ nativeClosedUpperBall P0 (4*R),Matrix.PosDef (fun i j => A i j y))
    (hAbound : ∀ y ∈ nativeClosedUpperBall P0 (4*R),∀ i j,‖A i j y‖ ≤ Λ)
    (hell : ∀ y ∈ nativeClosedUpperBall P0 (4*R),∀ ξ : Fin (m+1) → ℝ,
      α*∑ i,ξ i*ξ i ≤ ∑ i,∑ j,A i j y*ξ j*ξ i)
    (a : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
    (hArep : ∀ i j,(a i j : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] A i j)
    (U : H10SpaceOn (m+1) (HalfSpace.upper (m+1)))
    (F : Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (f : Fin (m+1) → EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hF : ∀ i,(F i : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] f i)
    (hf : ∀ i,HolderOnWith M γ (f i) (nativeClosedUpperBall P0 (4*R)))
    (hWeak : ∀ V : H10SpaceOn (m+1) (HalfSpace.upper (m+1)),
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∉ ball P0 (4*R) →
        wkpBaseCoordinateCLM (V : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) x=0) →
      variableCoeffForm (multiplicationCoefficientOperator a) U V =
        ∑ i,⟪F i,derivCoordCLM i V⟫_ℝ) :
    ∃ (r : ℝ) (C : ℝ≥0)
      (G : Fin (m+1) → EuclideanSpace ℝ (Fin (m+1)) → ℝ),
      0 < r ∧ r ≤ R/16 ∧
      (∀ i,ContinuousOn (G i) (closure (HalfSpace.upper (m+1) ∩ ball P0 r))) ∧
      (∀ i,G i =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1) ∩ ball P0 r)]
        wkpCoordinateCLM (singleDerivIndex (m+1) i)
          (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))) ∧
      ∀ i,HolderOnWith C γ (G i) (closure (HalfSpace.upper (m+1) ∩ ball P0 r)) := by
  classical
  obtain ⟨r0,η,C0,G0,hr0,hr0R,hη,hη1,hG0Cont,hG0AE,hG0Holder⟩ :=
    exists_actual_flat_linear_closed_gradient hq2 hq P0 hP0 hR hα hΛ hγ0 hγ1
      A hA hPos hAbound hell a hArep U F f hF hf hWeak
  let S0 := HalfSpace.upper (m+1)∩ball P0 r0
  have hS0 : IsOpen S0 := (HalfSpace.isOpen_upper (m+1)).inter isOpen_ball
  have hPc : P0∈closure (HalfSpace.upper (m+1)) := by
    have hp : P0∈frontier (HalfSpace.upper (m+1)) := by
      simpa only [HalfSpace.frontier_upper] using hP0
    exact frontier_subset_closure hp
  obtain ⟨x0,hx0,hx0dist⟩ := Metric.mem_closure_iff.mp hPc (r0/2) (half_pos hr0)
  have hx0Ball : x0∈ball P0 r0 := by
    change dist x0 P0<r0
    have hh : dist x0 P0<r0/2 := by simpa only [dist_comm] using hx0dist
    linarith only [hh,hr0]
  have hx0S : x0∈S0 := ⟨hx0,hx0Ball⟩
  let B0 : ℝ := (∑ i : Fin (m+1),‖G0 i x0‖)+(C0 : ℝ)*(2*r0)^(η : ℝ)+1
  have hB0 : 0≤B0 := by dsimp only [B0]; positivity
  have hPointBound (i : Fin (m+1)) (x : EuclideanSpace ℝ (Fin (m+1))) (hx : x∈S0) :
      ‖G0 i x‖≤B0 := by
    have hDiff : ‖G0 i x-G0 i x0‖≤(C0 : ℝ)*dist x x0^(η : ℝ) := by
      simpa only [dist_eq_norm] using
        (hG0Holder i).dist_le (subset_closure hx) (subset_closure hx0S)
    have hDist : dist x x0≤2*r0 := native_flat_patch_diameter P0 x x0 hx.2 hx0Ball
    have hPower := Real.rpow_le_rpow dist_nonneg hDist η.coe_nonneg
    have hValue : ‖G0 i x0‖≤∑ j : Fin (m+1),‖G0 j x0‖ :=
      Finset.single_le_sum (fun j (_ : j∈Finset.univ) => norm_nonneg (G0 j x0))
        (Finset.mem_univ i)
    calc
      _ = ‖(G0 i x-G0 i x0)+G0 i x0‖ := by rw [sub_add_cancel]
      _ ≤ ‖G0 i x-G0 i x0‖+‖G0 i x0‖ := norm_add_le _ _
      _ ≤ (C0 : ℝ)*(2*r0)^(η : ℝ)+(∑ j : Fin (m+1),‖G0 j x0‖) :=
        add_le_add (hDiff.trans (mul_le_mul_of_nonneg_left hPower C0.coe_nonneg)) hValue
      _ ≤ B0 := by dsimp only [B0]; linarith
  have hBound0 (i : Fin (m+1)) :
      ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x∈ball P0 r0 → ‖wkpCoordinateCLM (singleDerivIndex (m+1) i)
          (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) x‖≤B0 := by
    have hRead := (ae_restrict_iff' hS0.measurableSet).mp (hG0AE i)
    change ∀ᵐ x ∂volume.restrict (HalfSpace.upper (m+1)),_
    filter_upwards [ae_restrict_of_ae hRead,
      ae_restrict_mem (HalfSpace.isOpen_upper (m+1)).measurableSet] with x hEq hxU hxBall
    exact (congrArg (fun v : ℝ => ‖v‖) (hEq ⟨hxU,hxBall⟩).symm).trans_le
      (hPointBound i x ⟨hxU,hxBall⟩)
  let R1 := r0/16
  have hR1 : 0<R1 := by dsimp only [R1]; positivity
  have hR1R : R1≤R := by dsimp only [R1]; linarith only [hr0R,hR,hr0]
  have h4R1r0 : 4*R1≤r0 := by dsimp only [R1]; linarith only [hr0]
  have h4R1R : 4*R1≤4*R := by linarith only [hR1R]
  have hInputSub : nativeClosedUpperBall P0 (4*R1)⊆nativeClosedUpperBall P0 (4*R) :=
    fun x hx => ⟨hx.1,(ball_subset_ball h4R1R) hx.2⟩
  have hWeak1 : ∀ V : H10SpaceOn (m+1) (HalfSpace.upper (m+1)),
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x∉ball P0 (4*R1) →
        wkpBaseCoordinateCLM (V : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) x=0) →
      variableCoeffForm (multiplicationCoefficientOperator a) U V=
        ∑ i,⟪F i,derivCoordCLM i V⟫_ℝ := by
    intro V hV
    apply hWeak V
    filter_upwards [hV] with x hx hnot
    exact hx (fun h => hnot ((ball_subset_ball h4R1R) h))
  have hGradient : ∀ i : Fin (m+1),∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x∈ball P0 (4*R1) → ‖wkpCoordinateCLM (singleDerivIndex (m+1) i)
        (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) x‖≤B0 := by
    intro i
    filter_upwards [hBound0 i] with x hx hxBall
    exact hx ((ball_subset_ball h4R1r0) hxBall)
  obtain ⟨r,C,G,hr,hrR1,hGCont,hGAE,hGHolder⟩ :=
    exists_actual_flat_linear_boundary_gradient_of_gradient_bound
      hq2 hq P0 hP0 hR1 hα hΛ hγ0 hγ1 B0 hB0 A
      (fun i j => (hA i j).mono hInputSub)
      (fun x hx => hPos x (hInputSub hx))
      (fun x hx => hAbound x (hInputSub hx))
      (fun x hx => hell x (hInputSub hx)) a hArep U F f hF
      (fun i => (hf i).mono hInputSub) hWeak1 hGradient
  let S := HalfSpace.upper (m+1)∩ball P0 r
  have hSΩ : S⊆HalfSpace.upper (m+1)∩ball P0 R1 := by
    intro x hx
    exact ⟨hx.1,(ball_subset_ball (by linarith only [hrR1,hR1] : r≤R1)) hx.2⟩
  have hEach (i : Fin (m+1)) :
      ∃ Gi : EuclideanSpace ℝ (Fin (m+1))→ℝ,
        ContinuousOn Gi (closure S) ∧ EqOn Gi (G i) S ∧
        HolderOnWith C γ Gi (closure S) :=
    exists_actual_holder_extension_to_closure (G i) S C γ hγ0 (hGHolder i)
  choose Gi hGiCont hGiEq hGiHolder using hEach
  refine ⟨r,C,Gi,hr,hrR1.trans (div_le_div_of_nonneg_right hR1R (by norm_num)),
    hGiCont,?_,hGiHolder⟩
  intro i
  have hAE : Gi i =ᵐ[domainMeasure (m+1) S] G i :=
    (ae_restrict_mem ((HalfSpace.isOpen_upper (m+1)).inter isOpen_ball).measurableSet).mono
      (fun x hx => hGiEq i hx)
  exact hAE.trans ((hGAE i).filter_mono (ae_mono (domainMeasure_le hSΩ)))

end WeightedCalderon.CriticalRegularity
