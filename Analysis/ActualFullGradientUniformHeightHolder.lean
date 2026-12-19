module
public import ActualInteriorBallOscillationFromBoundaryTrace
public import ActualHolderPDEGradientRepresentative
public import NativeFlatBoundaryHeightGeometry
public import PDE.Elliptic.Regularity.Interior.Schauder.Variable.BoundedGradient
public import PDE.Elliptic.Regularity.Interior.Schauder.Campanato.MeanSquare
import Mathlib.Tactic

/-! Uniform prescribed-exponent interior Holder control on balls scaled by the
actual distance to the flat boundary. The full local weak equation and original
halfball trace error construct the estimate; no local Holder certificate is an
input. The bounded-gradient estimate is an intermediate hypothesis, discharged
by the first boundary gain when this helper is used for Schauder regularity.
Adapted with attribution from PDEAtlas (Apache 2.0, PDEAtlas Team),
Variable/BoundedGradient and Campanato/MeanSquare; true Mathlib measure
calculus and the reviewed original-gradient oscillation lemma are reused.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace
open PDE.Elliptic.Regularity.Campanato
open scoped ENNReal NNReal Sobolev InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_full_gradient_uniform_height_holder
    {n : ℕ} [Fact (0 < n)] {q : ℝ≥0∞} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < n then Inequalities.pStar n 2 else 4 : ℝ≥0))
    {α Λ : ℝ} (hα : 0 < α) (hΛ : 0 ≤ Λ) {K M γ : ℝ≥0}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) {H B0 : ℝ} (hH : 0 ≤ H) (hB0 : 0 ≤ B0) :
    ∃ C : ℝ≥0, ∀ (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω)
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
        (restrictCLM hΩ.measurableSet hΩU U) y‖ ≤ B0) →
    ∀ G : Fin n → EuclideanSpace ℝ (Fin n) → ℝ,
    (∀ i,ContinuousOn (G i) Ω) →
    (∀ i,G i =ᵐ[domainMeasure n Ω]
      wkpCoordinateCLM (singleDerivIndex n i)
        (restrictCLM hΩ.measurableSet hΩU U)) →
    ∀ x : EuclideanSpace ℝ (Fin n),x ∈ HalfSpace.upper n →
    ball x (x (PDE.Common.lastIndex (n := n))/2) ⊆ Ω →
    ∀ c : Fin n → ℝ,
    (∀ i,(⨍ y in ball (nativeFlatBoundaryFoot x)
      (2*x (PDE.Common.lastIndex (n := n))),
        ‖wkpCoordinateCLM (singleDerivIndex n i) U y-c i‖^2
          ∂domainMeasure n (HalfSpace.upper n)) ≤
      H*(2*x (PDE.Common.lastIndex (n := n)))^(2*(γ : ℝ))) →
    ∀ i : Fin n,HolderOnWith C γ (G i)
      (ball x (x (PDE.Common.lastIndex (n := n))/64)) := by
  classical
  letI : NeZero n := ⟨(Fact.out : 0 < n).ne'⟩
  obtain ⟨C0,hC0,hEstimate⟩ :=
    exists_meanSquare_gradient_estimate_of_bounded_gradient
      hq2 hq hα hΛ hB0 (K := K) (M := M) hγ1
  obtain ⟨L,hL,hRepresentative⟩ :=
    exists_holderOnWith_representative_of_meanSquare (n := n) hγ0
  let Afix : ℝ := (8:ℝ)^n*H*(8:ℝ)^(2*(γ : ℝ))+1
  let Q : ℝ := C0*Afix
  have hAfix : 0 < Afix := by dsimp only [Afix]; positivity
  have hQ : 0 < Q := mul_pos hC0 hAfix
  let N : ℝ≥0 := ⟨Real.sqrt Q,Real.sqrt_nonneg Q⟩
  have hN : (N : ℝ)^2=Q := Real.sq_sqrt hQ.le
  refine ⟨L*N,?_⟩
  intro Ω hΩ hΩU a A hA hrep hAbound hell U F f hf hF hu hBound
    G hGCont hGAE x hx hRoom c hTrace i
  let t := x (PDE.Common.lastIndex (n := n))
  let P := nativeFlatBoundaryFoot x
  let R := t/4
  let Uloc : H1SpaceOn n Ω := restrictCLM hΩ.measurableSet hΩU U
  let v : EuclideanSpace ℝ (Fin n) → ℝ :=
    Ω.indicator (wkpCoordinateCLM (singleDerivIndex n i) Uloc)
  have ht : 0 < t := hx
  have hR : 0 < R := by dsimp only [R]; positivity
  have h8R : (8:ℝ)*R=2*t := by dsimp only [R]; ring
  have hv : MemLp v 2 volume :=
    (memLp_indicator_iff_restrict hΩ.measurableSet.nullMeasurableSet).mpr (Lp.memLp _)
  have hvrep {y : EuclideanSpace ℝ (Fin n)} {s : ℝ}
      (hs : ball y s ⊆ Ω) :
      v =ᵐ[volume.restrict (ball y s)]
        wkpCoordinateCLM (singleDerivIndex n i) Uloc :=
    (ae_restrict_mem isOpen_ball.measurableSet).mono
      (fun z hz => indicator_of_mem (hs hz) _)
  have hSmall (y : EuclideanSpace ℝ (Fin n)) (hy : y ∈ ball x R) :
      ball y R ⊆ Ω := by
    apply Set.Subset.trans ?_ hRoom
    intro z hz
    apply (dist_triangle z y x).trans_lt
    have hzy : dist z y < R := hz
    have hyx : dist y x < R := hy
    dsimp only [R] at hzy hyx
    dsimp only [t] at *
    linarith only [hzy,hyx]
  have hBig (y : EuclideanSpace ℝ (Fin n)) (hy : y ∈ ball x R) :
      ball y R ⊆ ball P ((8:ℝ)*R) := by
    intro z hz
    have hxp : dist x P=t := by
      dsimp only [P]
      rw [dist_nativeFlatBoundaryFoot,abs_of_pos ht]
    have hzyp := dist_triangle z x P
    have hzyx := dist_triangle z y x
    have hzy : dist z y < R := hz
    have hyx : dist y x < R := hy
    change dist z P < (8:ℝ)*R
    dsimp only [R] at *
    linarith only [hzyp,hzyx,hzy,hyx,hxp,ht]
  have hav {y : EuclideanSpace ℝ (Fin n)} {s : ℝ}
      (hs : ball y s ⊆ Ω) :
      (⨍ z in ball y s,‖v z-⨍ w in ball y s,v w‖^2) =
      (⨍ z in ball y s,‖wkpCoordinateCLM (singleDerivIndex n i) Uloc z-
        ⨍ w in ball y s,wkpCoordinateCLM (singleDerivIndex n i) Uloc w‖^2) := by
    rw [average_congr (hvrep hs)]
    exact average_congr ((hvrep hs).fun_comp (fun z =>
      ‖z-⨍ w in ball y s,wkpCoordinateCLM (singleDerivIndex n i) Uloc w‖^2))
  have hOuter (y : EuclideanSpace ℝ (Fin n)) (hy : y ∈ ball x R) :
      (⨍ z in ball y R,‖wkpCoordinateCLM (singleDerivIndex n i) Uloc z-
        ⨍ w in ball y R,wkpCoordinateCLM (singleDerivIndex n i) Uloc w‖^2) ≤
      (8:ℝ)^n*(H*((8:ℝ)*R)^(2*(γ : ℝ))) := by
    have hs := hSmall y hy
    have hUpper := hs.trans hΩU
    have hh := actual_interior_ball_oscillation_le_boundary_trace
      (wkpCoordinateCLM (singleDerivIndex n i) U) P
      (nativeFlatBoundaryFoot_mem_boundary x) y hR (by norm_num : (0:ℝ)<8)
      hUpper (hBig y hy) (by rw [h8R]; exact hTrace i)
    have hMeanEq := setAverage_comp_gradient_restrict hΩ.measurableSet hΩU U i hs
      (fun z => z)
    rw [hMeanEq]
    have hOscEq := setAverage_comp_gradient_restrict hΩ.measurableSet hΩU U i hs
      (fun z => ‖z-⨍ w in ball y R,wkpCoordinateCLM (singleDerivIndex n i) U w‖^2)
    exact hOscEq.trans_le hh
  have hCamp (y : EuclideanSpace ℝ (Fin n)) (hy : y ∈ ball x R)
      (s : ℝ) (hs : 0 < s) (hsR : s ≤ R) :
      (⨍ z in closedBall y s,‖v z-⨍ w in closedBall y s,v w‖^2) ≤
        (N*s^(γ : ℝ))^2 := by
    have hyΩ : y ∈ Ω := hSmall y hy (mem_ball_self hR)
    have hsΩ : ball y s ⊆ Ω := (ball_subset_ball hsR).trans (hSmall y hy)
    have hd := hEstimate hΩ a A hA hrep Uloc F f hf hF hu
      y R hR (hSmall y hy) (hAbound y hyΩ) (hell y hyΩ)
      (fun j => (hBound j).filter_mono (ae_mono (domainMeasure_le (hSmall y hy))))
      s hs hsR i
    rw [← hav hsΩ] at hd
    have hballs : closedBall y s =ᵐ[volume] ball y s :=
      (ae_eq_of_subset_of_measure_ge ball_subset_closedBall
        (Measure.addHaar_closedBall_eq_addHaar_ball volume y s).le
        isOpen_ball.measurableSet.nullMeasurableSet measure_closedBall_lt_top.ne).symm
    simp_rw [setAverage_congr hballs]
    calc
      _ ≤ C0*(s/R)^(2*(γ : ℝ))*
          ((8:ℝ)^n*(H*((8:ℝ)*R)^(2*(γ : ℝ)))+R^(2*(γ : ℝ))) :=
        hd.trans (mul_le_mul_of_nonneg_left
          (add_le_add (hOuter y hy) le_rfl)
          (mul_nonneg hC0.le (Real.rpow_nonneg (div_nonneg hs.le hR.le) _)))
      _ = _ := by
        have hp := Real.rpow_mul_natCast hs.le (γ : ℝ) 2
        norm_num only [Nat.cast_ofNat] at hp
        rw [mul_pow (N : ℝ),hN,← hp,mul_comm (γ : ℝ) 2,
          Real.div_rpow hs.le hR.le,Real.mul_rpow (by norm_num : (0:ℝ)≤8) hR.le]
        dsimp only [Q,Afix]
        field_simp [(Real.rpow_pos_of_pos hR (2*(γ : ℝ))).ne']
        <;> ring
  obtain ⟨g,hg,hgHolder,hgAE⟩ := hRepresentative v N
    (fun _ _ => hv.mono_measure Measure.restrict_le_self) x R hR hCamp
  have hFinalSub : ball x (R/8) ⊆ Ω :=
    (ball_subset_ball (by dsimp only [R]; linarith only [ht] : R/8 ≤ t/2)).trans hRoom
  have hGNative : G i =ᵐ[volume.restrict (ball x (R/8))]
      wkpCoordinateCLM (singleDerivIndex n i) Uloc :=
    (hGAE i).filter_mono (ae_mono (domainMeasure_le hFinalSub))
  have hGHolder := actual_holderOnWith_of_open_ae_eq
    (ball x (R/8)) isOpen_ball (G i) g (hGCont i |>.mono hFinalSub)
    hg.continuousOn (hGNative.trans ((hvrep hFinalSub).symm.trans hgAE.symm)) hgHolder
  exact hGHolder.mono (ball_subset_ball
    (by dsimp only [R]; linarith only [ht] : t/64 ≤ R/8))

end WeightedCalderon.CriticalRegularity
