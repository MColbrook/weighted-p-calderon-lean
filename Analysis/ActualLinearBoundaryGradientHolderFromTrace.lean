module
public import ActualLinearGradientHeightHolder
public import ActualPointwiseBoundaryTraceFromMeanSquare
public import ActualHalfballTraceComparison
public import FlatTraceApproachOscillation
public import HeightOscillationHolder
import Mathlib.Tactic

/-! The TRUE local linear PDE and genuine SAME-field halfball trace errors
construct one actual continuous weak-gradient representative that is Holder
all the way toward the physical boundary. The trace is not supplied with any
Holder hypothesis: its variation is derived from the same genuine L2 field.
Interior Holder estimates, ball energy, pointwise approach, foot geometry and
the height interpolation are all derived. This theorem retains literal
halfball trace/error budgets as its interface; the original local Dirichlet
PDE trace construction supplies them in the following composition.
Mathlib/PDEAtlas and independently reviewed project proofs attributed.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal Sobolev InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_linear_boundary_gradient_holder_from_trace
    {n : ℕ} [Fact (0 < n)] {q : ℝ≥0∞} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < n then Inequalities.pStar n 2 else 4 : ℝ≥0))
    {α Λ : ℝ} (hα : 0 < α) (hΛ : 0 ≤ Λ) {K M γ : ℝ≥0}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) {H B : ℝ} (hH : 0 ≤ H) (hB : 0 ≤ B)
    {R : ℝ} (hR : 0 < R) :
    ∃ (ρ : ℝ) (η C : ℝ≥0),0 < ρ ∧ ρ ≤ 1/4 ∧ ρ ≤ R/16 ∧ 0 < η ∧ η < 1 ∧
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
      ∀ (S : Set (EuclideanSpace ℝ (Fin n)))
        (c : Fin n → EuclideanSpace ℝ (Fin n) → ℝ),
      S ⊆ HalfSpace.upper n →
      (∀ x ∈ S,x (PDE.Common.lastIndex (n := n)) ≤ ρ) →
      (∀ x ∈ S,ball x (x (PDE.Common.lastIndex (n := n))/2) ⊆ Ω) →
      (∀ x ∈ S,∀ y ∈ S,dist x y ≤ min (1/4) (R/8)) →
      (∀ P ∈ nativeFlatBoundaryFoot '' S,∀ j : Fin n,‖c j P‖^2 ≤ B) →
      (∀ P ∈ nativeFlatBoundaryFoot '' S,∀ r : ℝ,0 < r → r ≤ R → ∀ j : Fin n,
        (⨍ y in ball P r,‖wkpCoordinateCLM (singleDerivIndex n j) U y-c j P‖^2
          ∂domainMeasure n (HalfSpace.upper n)) ≤ H*r^(γ : ℝ)) →
      ∃ G : Fin n → EuclideanSpace ℝ (Fin n) → ℝ,
        (∀ i,ContinuousOn (G i) Ω) ∧
        (∀ i,G i =ᵐ[domainMeasure n Ω]
          wkpCoordinateCLM (singleDerivIndex n i) (restrictCLM hΩ.measurableSet hΩU U)) ∧
        ∀ i,HolderOnWith C η (G i) S := by
  classical
  obtain ⟨ρI,Ci,hρI,hρIHalf,hCi,hHeightPDE⟩ :=
    exists_actual_linear_gradient_height_holder hq2 hq hα hΛ
      (K := K) (M := M) hγ0 hγ1 hH hB
  obtain ⟨b,Cp,hb,hb1,hCp,hPoint⟩ :=
    exists_actual_boundary_point_power_of_halfball_meanSquare (n := n)
      (γ/2) γ (by positivity) hγ0 hγ1
      (κ := (1:ℝ)/64) (Ci := Ci) (H := H)
      (by norm_num) (by norm_num) hCi.le hH
  let a : ℝ≥0 := γ/2
  let e : ℝ≥0 := min a b
  have ha : 0 < a := by dsimp only [a]; positivity
  have ha1 : a < 1 := by dsimp only [a]; linarith only [hγ1]
  have he : 0 < e := lt_min ha hb
  let Ct : ℝ≥0 :=
    ⟨Real.sqrt ((2*(1+(2:ℝ)^n*(2:ℝ)^(γ : ℝ)))*H),Real.sqrt_nonneg _⟩
  let Cb : ℝ := 2*Cp+(Ct : ℝ)*(3:ℝ)^(a : ℝ)
  have hCb : 0 ≤ Cb := by dsimp only [Cb]; positivity
  obtain ⟨η,C,hη,hη1,hInterpolate⟩ :=
    exists_holder_of_boundary_oscillation_and_actual_height_estimate
      (X := EuclideanSpace ℝ (Fin n)) (F := ℝ)
      a e ha he ha1 ((1:ℝ)/128) Cb Ci (by norm_num) (by norm_num) hCb hCi.le
  let ρ : ℝ := min ρI (min (1/4) (R/16))
  have hρ : 0 < ρ := lt_min hρI (lt_min (by norm_num) (by positivity))
  have hρI' : ρ ≤ ρI := min_le_left _ _
  have hρQuarter : ρ ≤ 1/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hρR : ρ ≤ R/16 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ρ,η,C,hρ,hρQuarter,hρR,hη,hη1,?_⟩
  intro Ω hΩ hΩU aLp A hA hrep hAbound hell U F f hf hF hWeak
    S c hS hHeight hRoom hDiam hc hTrace
  obtain ⟨G,hG⟩ := exists_actual_continuous_gradient_of_holder_PDE
    hq2 hq hα hΛ hγ0 hγ1 hΩ aLp A hA hrep hAbound hell
      (restrictCLM hΩ.measurableSet hΩU U) F f hf hF hWeak
  have hGCont := fun i => (hG i).1
  have hGAE := fun i => (hG i).2
  have hFoot (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ S) :
      nativeFlatBoundaryFoot x ∈ nativeFlatBoundaryFoot '' S := mem_image_of_mem _ hx
  have hMeanAt (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ S) (i : Fin n) :
      (⨍ y in ball (nativeFlatBoundaryFoot x)
        (2*x (PDE.Common.lastIndex (n := n))),
          ‖wkpCoordinateCLM (singleDerivIndex n i) U y-c i (nativeFlatBoundaryFoot x)‖^2
          ∂domainMeasure n (HalfSpace.upper n)) ≤
        H*(2*x (PDE.Common.lastIndex (n := n)))^(γ : ℝ) := by
    have ht : 0 < x (PDE.Common.lastIndex (n := n)) := hS hx
    apply hTrace _ (hFoot x hx) _ (by positivity)
    exact (by linarith only [hHeight x hx,hρR,hR] :
      2*x (PDE.Common.lastIndex (n := n)) ≤ R)
  have hHolderAt (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ S) (i : Fin n) :
      HolderOnWith
        (Real.toNNReal (Ci/(x (PDE.Common.lastIndex (n := n)))^(a : ℝ))) a
        (G i) (ball x (x (PDE.Common.lastIndex (n := n))/64)) :=
    hHeightPDE Ω hΩ hΩU aLp A hA hrep hAbound hell U F f hf hF hWeak
      G hGCont hGAE x (hS hx) ((hHeight x hx).trans hρI') (hRoom x hx)
      (fun j => c j (nativeFlatBoundaryFoot x)) (hc _ (hFoot x hx)) (hMeanAt x hx) i
  have hPointAt (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ S) (i : Fin n) :
      ‖G i x-c i (nativeFlatBoundaryFoot x)‖ ≤
        Cp*(x (PDE.Common.lastIndex (n := n)))^(b : ℝ) := by
    let t := x (PDE.Common.lastIndex (n := n))
    have ht : 0 < t := hS hx
    have hSmall : ball x (t/64) ⊆ Ω :=
      (ball_subset_ball (by linarith only [ht] : t/64 ≤ t/2)).trans (hRoom x hx)
    have hAE : G i =ᵐ[domainMeasure n Ω]
        wkpCoordinateCLM (singleDerivIndex n i) U :=
      (hGAE i).trans
        (restrictCLM_apply_ae hΩ.measurableSet hΩU U (singleDerivIndex n i))
    have hAEsmall : G i =ᵐ[volume.restrict (ball x ((1:ℝ)/64*t))]
        (fun y => wkpCoordinateCLM (singleDerivIndex n i) U y) := by
      have hh := hAE.filter_mono (ae_mono (domainMeasure_le hSmall))
      simpa only [show (1:ℝ)/64*t=t/64 by ring] using hh
    have hHolder : HolderOnWith (Real.toNNReal (Ci/t^((γ/2 : ℝ≥0) : ℝ))) (γ/2)
        (G i) (ball x ((1:ℝ)/64*t)) := by
      simpa only [a,show (1:ℝ)/64*t=t/64 by ring] using hHolderAt x hx i
    exact hPoint (wkpCoordinateCLM (singleDerivIndex n i) U) (G i) x (hS hx)
      ((hHeight x hx).trans (hρQuarter.trans (by norm_num)))
      (c i (nativeFlatBoundaryFoot x)) hAEsmall hHolder (hMeanAt x hx i)
  have hTraceHolder (i : Fin n) :
      HolderOnWith Ct a (c i) (nativeFlatBoundaryFoot '' S) := by
    apply actual_halfball_trace_holderOn_small_diameter
      (wkpCoordinateCLM (singleDerivIndex n i) U) (c i) (nativeFlatBoundaryFoot '' S)
      (by rintro _ ⟨x,hx,rfl⟩; exact nativeFlatBoundaryFoot_mem_boundary x) hR hH γ
    · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      have hh := nativeFlatBoundaryFoot_dist_le_triangle x y
      have htx : 0 < x (PDE.Common.lastIndex (n := n)) := hS hx
      have hty : 0 < y (PDE.Common.lastIndex (n := n)) := hS hy
      rw [abs_of_pos htx,abs_of_pos hty] at hh
      have hxR := (hHeight x hx).trans hρR
      have hyR := (hHeight y hy).trans hρR
      have hdR := (hDiam x hx y hy).trans (min_le_right _ _)
      linarith only [hh,hxR,hyR,hdR,hR]
    · intro P hP r hr hrR
      exact hTrace P hP r hr hrR i
  refine ⟨G,hGCont,hGAE,?_⟩
  intro i
  apply hInterpolate (G i) S (fun x => x (PDE.Common.lastIndex (n := n)))
    (fun _ hx => hS hx)
    (fun x hx y hy => (hDiam x hx y hy).trans
      ((min_le_left _ _).trans (by norm_num)))
  · apply actual_flat_trace_approach_oscillation (G i) (c i) S a b Ct hCp.le hS
      (fun x hx => (hHeight x hx).trans hρQuarter)
      (fun x hx y hy => (hDiam x hx y hy).trans (min_le_left _ _))
      (fun x hx => hPointAt x hx i) (hTraceHolder i)
  · intro x hx y hy hNear
    let t := x (PDE.Common.lastIndex (n := n))
    have ht : 0 < t := hS hx
    have hxBall : x ∈ ball x (t/64) := by simpa only [mem_ball,dist_self] using (by positivity : (0:ℝ)<t/64)
    have hyBall : y ∈ ball x (t/64) := by
      rw [mem_ball,dist_comm]
      linarith only [hNear,ht]
    have hh := (hHolderAt x hx i).dist_le hxBall hyBall
    have hCoef : 0 ≤ Ci/t^(a : ℝ) := by positivity
    change dist (G i x) (G i y) ≤ (Real.toNNReal (Ci/t^(a : ℝ)) : ℝ)*dist x y^(a : ℝ) at hh
    rw [Real.coe_toNNReal _ hCoef] at hh
    have hNorm : ‖G i x-G i y‖ ≤ (Ci/t^(a : ℝ))*dist x y^(a : ℝ) := by
      simpa only [dist_eq_norm] using hh
    calc
      _ ≤ (Ci/t^(a : ℝ))*dist x y^(a : ℝ) := hNorm
      _ = Ci*(dist x y/t)^(a : ℝ) := by
        rw [Real.div_rpow dist_nonneg ht.le]
        ring

end WeightedCalderon.CriticalRegularity
