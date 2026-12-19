module
public import ActualHolderPDEGradientRepresentative
public import NativeFlatBoundaryHeightGeometry
public import ActualInteriorBallEnergyFromBoundaryTrace
public import PDE.Elliptic.Regularity.Interior.Schauder.Variable.Restriction
import Mathlib.Tactic

/-!
The TRUE local linear PDE and genuine physical trace/error budgets construct
the height-normalized Holder estimate for the SAME actual continuous weak
gradient. No local Holder certificate is supplied. Constants precede ALL
actual coefficients, states, forcing representatives, centres and trace
vectors. The native restriction is the real graph restriction of the SAME
upper-halfspace H1 state. All mean energies and radius/volume estimates are
derived from original gradient coordinates. Attributed Mathlib/PDEAtlas and
independently AI-reviewed project Campanato/trace proofs reused. Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal Sobolev InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_linear_gradient_height_holder
    {n : ℕ} [Fact (0 < n)] {q : ℝ≥0∞} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < n then Inequalities.pStar n 2 else 4 : ℝ≥0))
    {α Λ : ℝ} (hα : 0 < α) (hΛ : 0 ≤ Λ) {K M γ : ℝ≥0}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) {H B : ℝ} (hH : 0 ≤ H) (hB : 0 ≤ B) :
    ∃ ρ C : ℝ,0 < ρ ∧ ρ ≤ 1/2 ∧ 0 < C ∧
      ∀ (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω)
        (hΩU : Ω ⊆ HalfSpace.upper n),
      ∀ (a : Fin n → Fin n → DerivLp n ∞ Ω)
        (A : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ i j,HolderOnWith K γ (A i j) Ω) →
      (∀ i j,(a i j : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[domainMeasure n Ω] A i j) →
      (∀ y ∈ Ω,∀ i j,‖A i j y‖ ≤ Λ) →
      (∀ y ∈ Ω,∀ ξ : Fin n → ℝ,
        α*∑ i,ξ i*ξ i ≤ ∑ i,∑ j,A i j y*ξ j*ξ i) →
      ∀ (U : H1SpaceOn n (HalfSpace.upper n)) (F : Fin n → DerivLp n 2 Ω)
        (f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ i,HolderOnWith M γ (f i) Ω) →
      (∀ i,(F i : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[domainMeasure n Ω] f i) →
      (∀ V : H10SpaceOn n Ω,
        interiorVariableCoeffForm (multiplicationCoefficientOperator a)
          (restrictCLM hΩ.measurableSet hΩU U) V =
          ∑ i,⟪F i,derivCoordCLM i V⟫_ℝ) →
      ∀ G : Fin n → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ i,ContinuousOn (G i) Ω) →
      (∀ i,G i =ᵐ[domainMeasure n Ω]
        wkpCoordinateCLM (singleDerivIndex n i) (restrictCLM hΩ.measurableSet hΩU U)) →
      ∀ (x : EuclideanSpace ℝ (Fin n)),x ∈ HalfSpace.upper n →
      x (PDE.Common.lastIndex (n := n)) ≤ ρ →
      ball x (x (PDE.Common.lastIndex (n := n))/2) ⊆ Ω →
      ∀ c : Fin n → ℝ,(∀ j,‖c j‖^2 ≤ B) →
      (∀ j,(⨍ y in ball (nativeFlatBoundaryFoot x)
        (2*x (PDE.Common.lastIndex (n := n))),
          ‖wkpCoordinateCLM (singleDerivIndex n j) U y-c j‖^2
            ∂domainMeasure n (HalfSpace.upper n)) ≤
        H*(2*x (PDE.Common.lastIndex (n := n)))^(γ : ℝ)) →
      ∀ i : Fin n,HolderOnWith
        (Real.toNNReal (C/(x (PDE.Common.lastIndex (n := n)))^((γ/2 : ℝ≥0) : ℝ)))
        (γ/2) (G i) (ball x (x (PDE.Common.lastIndex (n := n))/64)) := by
  obtain ⟨ρ0,C0,hρ0,hρ01,hC0,hLocal⟩ :=
    exists_uniform_outer_holder_gradient hq2 hq hα hΛ (K := K) (M := M) hγ0 hγ1
  let ρ : ℝ := min ρ0 (1/2)
  let T : ℝ := (n : ℝ)*(2*(4:ℝ)^n*H+2*B)
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  let C : ℝ := C0*Real.sqrt (T+1)*(2:ℝ)^((γ/2 : ℝ≥0) : ℝ)
  have hC : 0 < C := by
    dsimp only [C]
    exact mul_pos (mul_pos hC0 (Real.sqrt_pos.mpr (by linarith only [hT])))
      (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨ρ,C,lt_min hρ0 (by norm_num),min_le_right _ _,hC,?_⟩
  intro Ω hΩ hΩU a A hA hrep hAbound hell U F f hf hF hWeak
    G hGCont hGAE x hx htρ hRoom c hc hTrace i
  let t := x (PDE.Common.lastIndex (n := n))
  let P := nativeFlatBoundaryFoot x
  let R := t/2
  let Uloc : H1SpaceOn n Ω := restrictCLM hΩ.measurableSet hΩU U
  have ht : 0 < t := hx
  have htHalf : t ≤ 1/2 := htρ.trans (min_le_right _ _)
  have h2t : 2*t ≤ 1 := by linarith only [htHalf]
  have hR : 0 < R := half_pos ht
  have hRρ0 : R ≤ ρ0 :=
    (by dsimp only [R]; linarith only [ht] : R ≤ t).trans
      (htρ.trans (min_le_left _ _))
  have hRheight : R ≤ t := by dsimp only [R]; linarith only [ht]
  have hUpper : ball x R ⊆ HalfSpace.upper n :=
    native_ball_subset_upper_of_radius_le_height x hRheight
  have h4R : (4:ℝ)*R=2*t := by dsimp only [R]; ring
  have hBall : ball x R ⊆ ball P ((4:ℝ)*R) := by
    rw [h4R]
    exact native_ball_subset_boundary_double_height x hx hRheight
  have hPower : (2*t)^(γ : ℝ) ≤ 1 :=
    Real.rpow_le_one (by positivity) h2t γ.coe_nonneg
  have hEach (j : Fin n) :
      (⨍ y in ball x R,‖wkpCoordinateCLM (singleDerivIndex n j) Uloc y‖^2) ≤
        2*(4:ℝ)^n*H+2*B := by
    have hMeanEq :
        (⨍ y in ball x R,‖wkpCoordinateCLM (singleDerivIndex n j) Uloc y‖^2) =
          (⨍ y in ball x R,‖wkpCoordinateCLM (singleDerivIndex n j) U y‖^2) :=
      setAverage_comp_gradient_restrict hΩ.measurableSet hΩU U j hRoom (fun z => ‖z‖^2)
    have hh := actual_interior_ball_energy_le_boundary_trace
      (wkpCoordinateCLM (singleDerivIndex n j) U) P
      (nativeFlatBoundaryFoot_mem_boundary x) x hR (by norm_num : (0:ℝ)<4)
      hUpper hBall (by rw [h4R]; exact hTrace j)
    rw [h4R] at hh
    calc
      _ = (⨍ y in ball x R,‖wkpCoordinateCLM (singleDerivIndex n j) U y‖^2) := hMeanEq
      _ ≤ 2*(4:ℝ)^n*(H*(2*t)^(γ : ℝ))+2*‖c j‖^2 := hh
      _ ≤ 2*(4:ℝ)^n*(H*1)+2*B :=
        add_le_add
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hPower hH) (by positivity))
          (mul_le_mul_of_nonneg_left (hc j) (by norm_num))
      _ = _ := by ring
  let E := ∑ j : Fin n,⨍ y in ball x R,
    ‖wkpCoordinateCLM (singleDerivIndex n j) Uloc y‖^2
  have hE : 0 ≤ E :=
    Finset.sum_nonneg fun _ _ => average_nonneg fun _ => sq_nonneg _
  have hBudget : E ≤ T := by
    have hh := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hEach j)
    simpa only [E,T,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using hh
  obtain ⟨g,hg,hgHolder,hgAE⟩ :=
    hLocal hΩ a A hA hrep hAbound hell Uloc F f hf hF hWeak x R hR hRρ0 hRoom i
  have hSubSmall : ball x (R/32) ⊆ Ω :=
    (ball_subset_ball (by linarith only [hR] : R/32 ≤ R)).trans hRoom
  have hGNative :
      G i =ᵐ[volume.restrict (ball x (R/32))]
        wkpCoordinateCLM (singleDerivIndex n i) Uloc :=
    (hGAE i).filter_mono (ae_mono (domainMeasure_le hSubSmall))
  have hGHolder := actual_holderOnWith_of_open_ae_eq
    (ball x (R/32)) isOpen_ball (G i) g (hGCont i |>.mono hSubSmall)
    hg.continuousOn (hGNative.trans hgAE.symm) hgHolder
  have hRad : R/32=t/64 := by dsimp only [R]; ring
  rw [hRad] at hGHolder
  change HolderOnWith (Real.toNNReal (C0*Real.sqrt (E+1)/R^((γ/2 : ℝ≥0) : ℝ)))
    (γ/2) (G i) (ball x (t/64)) at hGHolder
  have hOldNN : 0 ≤ C0*Real.sqrt (E+1)/R^((γ/2 : ℝ≥0) : ℝ) := by positivity
  have hNewNN : 0 ≤ C/t^((γ/2 : ℝ≥0) : ℝ) := by positivity
  have hCoef :
      C0*Real.sqrt (E+1)/R^((γ/2 : ℝ≥0) : ℝ) ≤
        C/t^((γ/2 : ℝ≥0) : ℝ) := by
    calc
      _ ≤ C0*Real.sqrt (T+1)/R^((γ/2 : ℝ≥0) : ℝ) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt (add_le_add hBudget (le_rfl : (1:ℝ)≤1))) hC0.le)
          (Real.rpow_nonneg hR.le _)
      _ = _ := by
        dsimp only [R,C]
        rw [Real.div_rpow ht.le (by norm_num : (0:ℝ)≤2)]
        field_simp [(Real.rpow_pos_of_pos ht ((γ/2 : ℝ≥0) : ℝ)).ne',
          (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) ((γ/2 : ℝ≥0) : ℝ)).ne']
        <;> ring
  have hCoefNN :
      (Real.toNNReal (C0*Real.sqrt (E+1)/R^((γ/2 : ℝ≥0) : ℝ)) : ℝ) ≤
        (Real.toNNReal (C/t^((γ/2 : ℝ≥0) : ℝ)) : ℝ) := by
    rw [Real.coe_toNNReal _ hOldNN,Real.coe_toNNReal _ hNewNN]
    exact hCoef
  apply actual_holderOnWith_of_norm_distance_bound
  intro y hy z hz
  have hh := hGHolder.dist_le hy hz
  have hFirst : ‖G i y-G i z‖ ≤
      (Real.toNNReal (C0*Real.sqrt (E+1)/R^((γ/2 : ℝ≥0) : ℝ)) : ℝ)*
        dist y z^((γ/2 : ℝ≥0) : ℝ) := by
    simpa only [dist_eq_norm] using hh
  exact hFirst.trans (mul_le_mul_of_nonneg_right hCoefNN (Real.rpow_nonneg dist_nonneg _))

end WeightedCalderon.CriticalRegularity
