module

public import HalfspaceNormalMeasureDecay
public import NativeBoundedBallMeasureDecay

/-! Actual radius-uniform normal superlevel recurrence on nested half-balls.
The actual all-H1 normal law is tested with genuine compact smooth ball
cutoffs and the true hard tail. No normal trace, reflected PDE or supplied
recurrence is used. The forcing budget is displayed as M/R on the fixed
outer radius; the resulting constant precedes every radius and state.
This is the actual one-step PDE estimate before infinite iteration.
Reuse attributed native no-trace energy, reflected-function Sobolev,
finite-set height and pinned PDEAtlas actual ball cutoffs.
Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension
open SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal NNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option maxHeartbeats 13000000
set_option backward.isDefEq.respectTransparency false

theorem exists_halfspace_normal_ball_measure_decay {m : ℕ} [Fact (0 < m+1)]
    {q : ENNReal} (hq2 : 2≤q)
    (hq : q≤(if 2 < m+1 then SobolevSpace.Inequalities.pStar (m+1) 2 else 4 : NNReal))
    (hqtop : q≠∞) (α Λ M : ℝ) (hα : 0<α) (hΛ : 0≤Λ) (hM : 0≤M) :
    ∃ C : ℝ,0<C ∧
      ∀ P : EuclideanSpace ℝ (Fin (m+1)),P∈HalfSpace.boundary (m+1) →
      ∀ R : ℝ,0<R →
      ∀ (A : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
        (F : Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
        (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) (σ k0 : ℝ),
      0<σ → 0≤k0 →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x∈ball P R →
        wkpBaseCoordinateCLM U x≤1) →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x∈ball P R → k0<wkpBaseCoordinateCLM U x → ∀ ξ : Fin (m+1) → ℝ,
          (α*σ)*(∑ i,ξ i*ξ i)≤∑ i,∑ j,A i j x*ξ j*ξ i) →
      (∀ i j,∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x∈ball P R → k0<wkpBaseCoordinateCLM U x → ‖A i j x‖≤Λ*σ) →
      (∀ j,∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x∈ball P R → k0<wkpBaseCoordinateCLM U x → ‖F j x‖≤(M/R)*σ) →
      (∀ V : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)),
        nativeMatrixBilinear A (fun j => wkpCoordinateCLM (singleDerivIndex (m+1) j) U)
          (fun i => wkpCoordinateCLM (singleDerivIndex (m+1) i) V)=
            -(∑ j,⟪F j,wkpCoordinateCLM (singleDerivIndex (m+1) j) V⟫_ℝ)) →
      ∀ r ρ k h : ℝ,0<r → r<ρ → ρ≤R → k0≤k → k<h → h≤1 →
      let a := ((2*R)^(m+1))⁻¹*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
        (ball P r∩{x | h<wkpBaseCoordinateCLM U x})
      let e := ((2*R)^(m+1))⁻¹*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
        (ball P ρ∩{x | k<wkpBaseCoordinateCLM U x})
      a≤(C*(1+(R/(ρ-r))^2)/(h-k)^2)^(q.toReal/2)*e^(q.toReal/2) := by
  obtain ⟨Cs,hCs,hDecay⟩ := exists_halfspace_normal_relative_measure_decay (m := m) hq2 hq hqtop
  obtain ⟨D,hD,hcut⟩ := PDE.Elliptic.Regularity.DeGiorgi.exists_ball_cutoffs_with_derivative_bound
    (n := m+1)
  let K0 : ℝ := (16*((((m+1 : ℕ) : ℝ)^2)*max Λ α)^2+6*α^2)*((m+1 : ℕ) : ℝ)
  let C0 : ℝ := K0*D^2+8*((m+1 : ℕ) : ℝ)*M^2+1
  let C : ℝ := (4*Cs^2/α^2)*C0
  have hK0 : 0≤K0 := by dsimp only [K0];positivity
  have hC0 : 0<C0 := by dsimp only [C0];positivity
  have hfac : 0<4*Cs^2/α^2 := by positivity
  refine ⟨C,mul_pos hfac hC0,?_⟩
  intro P hP R hR A F U σ k0 hσ hk0 hupper hEll hAnorm hF hEq r ρ k h hr hrρ hρR hk0k hkh hh1 a e
  have hk : 0≤k := hk0.trans hk0k
  have hk1 : k≤1 := hkh.le.trans hh1
  obtain ⟨η,hη,hone,hη01,hηD⟩ := hcut P r ρ hr hrρ
  have hμE : domainMeasure (m+1) (HalfSpace.upper (m+1)) (ball P ρ)≠∞ := by
    exact (measure_ball_lt_top).ne
  have hEball : ball P ρ⊆ball P R := ball_subset_ball hρR
  have hupperE : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x∈ball P ρ →
      wkpBaseCoordinateCLM U x≤1 :=
    hupper.mono (fun x hx hy => hx (hEball hy))
  have hEllE : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x∈ball P ρ →
      k<wkpBaseCoordinateCLM U x → ∀ ξ : Fin (m+1) → ℝ,
        (α*σ)*(∑ i,ξ i*ξ i)≤∑ i,∑ j,A i j x*ξ j*ξ i :=
    hEll.mono (fun x hx hy hu => hx (hEball hy) (hk0k.trans_lt hu))
  have hAE (i j : Fin (m+1)) : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x∈ball P ρ →
      k<wkpBaseCoordinateCLM U x → ‖A i j x‖≤Λ*σ :=
    (hAnorm i j).mono (fun x hx hy hu => hx (hEball hy) (hk0k.trans_lt hu))
  have hFE (j : Fin (m+1)) : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x∈ball P ρ →
      k<wkpBaseCoordinateCLM U x → ‖F j x‖≤(M/R)*σ :=
    (hF j).mono (fun x hx hy hu => hx (hEball hy) (hk0k.trans_lt hu))
  have hd := hDecay P hP R hR (ball P ρ) isOpen_ball.measurableSet hμE hEball
    A F U k 1 α Λ σ (M/R) hk hk1 hα hΛ hσ (div_nonneg hM hR.le)
    hupperE hEllE hAE η hη01 hη
    (hEq (cutoffCLM (squaredCutoff η) (halfspaceUpperTailState k hk U)))
    (D/(ρ-r)) (div_nonneg hD.le (sub_pos.mpr hrρ).le) hηD hFE h hkh
    (ball P r) isOpen_ball.measurableSet (ball_subset_ball hrρ.le)
    (fun x hx => hone x (ball_subset_closedBall hx))
  have hheight : (1-k)^2≤1 := by nlinarith only [hk,hk1]
  have hraw :
      Cs^2*(2*R)^2*(K0*(D/(ρ-r))^2*(1-k)^2+8*((m+1 : ℕ) : ℝ)*(M/R)^2)/
        (α^2*(h-k)^2)≤C*(1+(R/(ρ-r))^2)/(h-k)^2 := by
    have hg : 0<ρ-r := sub_pos.mpr hrρ
    have hc : 0≤(R/(ρ-r))^2 := sq_nonneg _
    have ha0 : 0≤K0*D^2 := mul_nonneg hK0 (sq_nonneg _)
    have hm0 : 0≤8*((m+1 : ℕ) : ℝ)*M^2 := by positivity
    have hbracket : K0*D^2*(R/(ρ-r))^2+8*((m+1 : ℕ) : ℝ)*M^2≤
        C0*(1+(R/(ρ-r))^2) := by
      dsimp only [C0]
      nlinarith only [ha0,hm0,hc,mul_nonneg hm0 hc]
    have hfirst : K0*(D/(ρ-r))^2*(1-k)^2+8*((m+1 : ℕ) : ℝ)*(M/R)^2≤
        K0*(D/(ρ-r))^2+8*((m+1 : ℕ) : ℝ)*(M/R)^2 :=
      by
      have hc0 : 0≤K0*(D/(ρ-r))^2 := mul_nonneg hK0 (sq_nonneg _)
      have hs := mul_le_mul_of_nonneg_left hheight hc0
      simpa only [mul_one,add_comm] using add_le_add_right hs (8*((m+1 : ℕ) : ℝ)*(M/R)^2)
    calc
      _ ≤ Cs^2*(2*R)^2*(K0*(D/(ρ-r))^2+8*((m+1 : ℕ) : ℝ)*(M/R)^2)/
          (α^2*(h-k)^2) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfirst (by positivity)) (by positivity)
      _ = (4*Cs^2/α^2)*(K0*D^2*(R/(ρ-r))^2+8*((m+1 : ℕ) : ℝ)*M^2)/(h-k)^2 := by
        field_simp [hR.ne',hg.ne',hα.ne',(sub_pos.mpr hkh).ne']
        <;> ring
      _ ≤ (4*Cs^2/α^2)*(C0*(1+(R/(ρ-r))^2))/(h-k)^2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbracket hfac.le) (sq_nonneg _)
      _ = _ := by dsimp only [C];ring
  have hnonneg : 0≤Cs^2*(2*R)^2*(K0*(D/(ρ-r))^2*(1-k)^2+
      8*((m+1 : ℕ) : ℝ)*(M/R)^2)/(α^2*(h-k)^2) := by positivity
  have hd' : a≤(Cs^2*(2*R)^2*(K0*(D/(ρ-r))^2*(1-k)^2+
      8*((m+1 : ℕ) : ℝ)*(M/R)^2)/(α^2*(h-k)^2))^(q.toReal/2)*e^(q.toReal/2) := by
    simpa only [K0,Nat.cast_add,Nat.cast_one] using hd
  exact hd'.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hnonneg hraw (by positivity))
    (Real.rpow_nonneg (by positivity) _))

end WeightedCalderon.CriticalRegularity
