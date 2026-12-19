module
public import ActualFullGradientUniformHeightHolder
public import ActualSharpBoundaryPointFromMeanSquare
public import ActualSharpFlatTraceHolderGluing
public import ActualHalfballTraceComparison
import Mathlib.Tactic
/-! Prescribed-exponent boundary Holder reconstruction for the SAME actual gradient from the genuine local PDE and original full2gamma trace error. The original B0 bound is an honest intermediate input. All local Holder and trace variation conclusions are constructed. Attributed reviewed PDEAtlas/Mathlib Campanato, point averaging, trace comparison and native flat geometry proofs reused. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal Sobolev InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_full_boundary_gradient_holder_from_trace
    {n : ℕ} [Fact (0 < n)] {q : ℝ≥0∞} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < n then Inequalities.pStar n 2 else 4 : ℝ≥0))
    {α Λ : ℝ} (hα : 0 < α) (hΛ : 0 ≤ Λ) {K M γ : ℝ≥0}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) {H B0 : ℝ} (hH : 0 ≤ H) (hB0 : 0 ≤ B0)
    {R : ℝ} (hR : 0 < R) :
    ∃ (ρ : ℝ) (C : ℝ≥0),0 < ρ ∧ ρ ≤ R/16 ∧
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
      (∀ i,∀ᵐ y ∂domainMeasure n Ω,
        ‖wkpCoordinateCLM (singleDerivIndex n i)
          (restrictCLM hΩ.measurableSet hΩU U) y‖≤B0) →
      ∀ (S : Set (EuclideanSpace ℝ (Fin n)))
        (c : Fin n → EuclideanSpace ℝ (Fin n) → ℝ),
      S ⊆ HalfSpace.upper n →
      (∀ x ∈ S,x (PDE.Common.lastIndex (n := n)) ≤ ρ) →
      (∀ x ∈ S,ball x (x (PDE.Common.lastIndex (n := n))/2) ⊆ Ω) →
      (∀ x ∈ S,∀ y ∈ S,dist x y ≤ R/8) →
      (∀ P ∈ nativeFlatBoundaryFoot '' S,∀ r : ℝ,0 < r → r ≤ R → ∀ j : Fin n,
        (⨍ y in ball P r,‖wkpCoordinateCLM (singleDerivIndex n j) U y-c j P‖^2
          ∂domainMeasure n (HalfSpace.upper n)) ≤ H*r^(2*(γ : ℝ))) →
      ∃ G : Fin n → EuclideanSpace ℝ (Fin n) → ℝ,
        (∀ i,ContinuousOn (G i) Ω) ∧
        (∀ i,G i =ᵐ[domainMeasure n Ω]
          wkpCoordinateCLM (singleDerivIndex n i) (restrictCLM hΩ.measurableSet hΩU U)) ∧
        ∀ i,HolderOnWith C γ (G i) S := by
  classical
  obtain ⟨Ci,hHeightPDE⟩ :=
    exists_actual_full_gradient_uniform_height_holder hq2 hq hα hΛ
      (K := K) (M := M) hγ0 hγ1 hH hB0
  obtain ⟨Cp,hCp,hPoint⟩ :=
    exists_actual_boundary_point_same_holder_power_of_halfball_meanSquare (n := n)
      γ (κ := (1:ℝ)/64) (Ci := (Ci : ℝ)) (H := H)
      (by norm_num) (by norm_num) Ci.coe_nonneg hH
  let β : ℝ≥0 := 2*γ
  have hβdiv : β/2=γ := by dsimp only [β]; ring
  let Ct : ℝ≥0 :=
    ⟨Real.sqrt ((2*(1+(2:ℝ)^n*(2:ℝ)^(β : ℝ)))*H),Real.sqrt_nonneg _⟩
  obtain ⟨C,hGlue⟩ := exists_actual_same_exponent_flat_holder_of_point_trace
    (n := n) γ Ci (Real.toNNReal Cp) Ct (κ := (1:ℝ)/64) (by norm_num)
  let ρ : ℝ := R/16
  have hρ : 0<ρ := by dsimp only [ρ]; positivity
  refine ⟨ρ,C,hρ,le_rfl,?_⟩
  intro Ω hΩ hΩU aLp A hA hrep hAbound hell U F f hf hF hWeak hBound
    S c hS hHeight hRoom hDiam hTrace
  obtain ⟨G,hG⟩ := exists_actual_continuous_gradient_of_holder_PDE
    hq2 hq hα hΛ hγ0 hγ1 hΩ aLp A hA hrep hAbound hell
      (restrictCLM hΩ.measurableSet hΩU U) F f hf hF hWeak
  have hGCont := fun i => (hG i).1
  have hGAE := fun i => (hG i).2
  have hFoot (x : EuclideanSpace ℝ (Fin n)) (hx : x∈S) :
      nativeFlatBoundaryFoot x∈nativeFlatBoundaryFoot '' S := mem_image_of_mem _ hx
  have hMeanAt (x : EuclideanSpace ℝ (Fin n)) (hx : x∈S) (i : Fin n) :
      (⨍ y in ball (nativeFlatBoundaryFoot x)
        (2*x (PDE.Common.lastIndex (n := n))),
          ‖wkpCoordinateCLM (singleDerivIndex n i) U y-c i (nativeFlatBoundaryFoot x)‖^2
          ∂domainMeasure n (HalfSpace.upper n)) ≤
        H*(2*x (PDE.Common.lastIndex (n := n)))^(2*(γ : ℝ)) := by
    have ht : 0<x (PDE.Common.lastIndex (n := n)) := hS hx
    apply hTrace _ (hFoot x hx) _ (by positivity)
    have hh := hHeight x hx
    dsimp only [ρ] at hh
    linarith only [hh,hR]
  have hHolderAt (x : EuclideanSpace ℝ (Fin n)) (hx : x∈S) (i : Fin n) :
      HolderOnWith Ci γ (G i) (ball x (x (PDE.Common.lastIndex (n := n))/64)) :=
    hHeightPDE Ω hΩ hΩU aLp A hA hrep hAbound hell U F f hf hF hWeak hBound
      G hGCont hGAE x (hS hx) (hRoom x hx)
      (fun j => c j (nativeFlatBoundaryFoot x)) (hMeanAt x hx) i
  have hPointAt (x : EuclideanSpace ℝ (Fin n)) (hx : x∈S) (i : Fin n) :
      ‖G i x-c i (nativeFlatBoundaryFoot x)‖ ≤
        Cp*(x (PDE.Common.lastIndex (n := n)))^(γ : ℝ) := by
    let t := x (PDE.Common.lastIndex (n := n))
    have ht : 0<t := hS hx
    have hSmall : ball x (t/64)⊆Ω :=
      (ball_subset_ball (by linarith only [ht] : t/64≤t/2)).trans (hRoom x hx)
    have hAE : G i =ᵐ[domainMeasure n Ω] wkpCoordinateCLM (singleDerivIndex n i) U :=
      (hGAE i).trans (restrictCLM_apply_ae hΩ.measurableSet hΩU U (singleDerivIndex n i))
    have hAEsmall : G i =ᵐ[volume.restrict (ball x ((1:ℝ)/64*t))]
        (fun y => wkpCoordinateCLM (singleDerivIndex n i) U y) := by
      have hh := hAE.filter_mono (ae_mono (domainMeasure_le hSmall))
      simpa only [show (1:ℝ)/64*t=t/64 by ring] using hh
    have hHolder : HolderOnWith (Real.toNNReal (Ci : ℝ)) γ
        (G i) (ball x ((1:ℝ)/64*t)) := by
      simpa only [Real.toNNReal_coe,show (1:ℝ)/64*t=t/64 by ring] using hHolderAt x hx i
    exact hPoint (wkpCoordinateCLM (singleDerivIndex n i) U) (G i) x (hS hx)
      (c i (nativeFlatBoundaryFoot x)) hAEsmall hHolder (hMeanAt x hx i)
  have hTraceHolder (i : Fin n) :
      HolderOnWith Ct γ (c i) (nativeFlatBoundaryFoot '' S) := by
    have hh : HolderOnWith Ct (β/2) (c i) (nativeFlatBoundaryFoot '' S) := by
      apply actual_halfball_trace_holderOn_small_diameter
        (wkpCoordinateCLM (singleDerivIndex n i) U) (c i) (nativeFlatBoundaryFoot '' S)
        (by rintro _ ⟨x,hx,rfl⟩; exact nativeFlatBoundaryFoot_mem_boundary x) hR hH β
      · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
        have hh := nativeFlatBoundaryFoot_dist_le_triangle x y
        have htx : 0<x (PDE.Common.lastIndex (n := n)) := hS hx
        have hty : 0<y (PDE.Common.lastIndex (n := n)) := hS hy
        rw [abs_of_pos htx,abs_of_pos hty] at hh
        have hxR := hHeight x hx
        have hyR := hHeight y hy
        dsimp only [ρ] at hxR hyR
        have hdR := hDiam x hx y hy
        linarith only [hh,hxR,hyR,hdR,hR]
      · intro P hP r hr hrR
        simpa only [β,NNReal.coe_mul,NNReal.coe_ofNat] using hTrace P hP r hr hrR i
    simpa only [hβdiv] using hh
  refine ⟨G,hGCont,hGAE,?_⟩
  intro i
  apply hGlue (G i) (c i) S hS
  · intro x hx
    simpa only [show (1:ℝ)/64*x (PDE.Common.lastIndex (n := n))=
      x (PDE.Common.lastIndex (n := n))/64 by ring] using hHolderAt x hx i
  · intro x hx
    rw [Real.coe_toNNReal _ hCp.le]
    exact hPointAt x hx i
  · exact hTraceHolder i

end WeightedCalderon.CriticalRegularity
