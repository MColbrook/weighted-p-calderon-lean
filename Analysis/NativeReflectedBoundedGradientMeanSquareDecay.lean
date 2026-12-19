module
public import NativeCenteredReflectedComparison
public import RadialCoefficientBoundedGradientMeanSquareDecay
/-! Prescribed-exponent radial oscillation decay for the SAME actual
parity-reflected weak gradient. The finite-domain divergence-free baseline
allows nonzero forcing centre values and tangential jumps. Bounded gradient
is an honest auxiliary hypothesis supplied by the first boundary gain.
Codex AI; baseline and reflection from the attributed native project
proofs; full-exponent Campanato iteration adapted from pinned PDEAtlas
BoundedGradient (Apache-2.0). No reflected Holder certificate is assumed. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal Sobolev InnerProductSpace
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_reflected_forcing_bounded_gradient_meanSquare_decay
    {m : ℕ} [Fact (0 < m+1)]
    {q : ℝ≥0∞} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < m+1 then Inequalities.pStar (m+1) 2 else 4 : ℝ≥0))
    {α Λ B0 : ℝ} (hα : 0 < α) (hΛ : 0 ≤ Λ) (hB0 : 0 ≤ B0)
    {K M γ : ℝ≥0} (hγ1 : γ < 1) :
    ∃ C : ℝ,0 < C ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))},IsOpen Ω →
      ∀ [IsFiniteMeasure (domainMeasure (m+1) Ω)],
      ∀ (a : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ Ω)
        (A : Fin (m+1)→Fin (m+1)→EuclideanSpace ℝ (Fin (m+1))→ℝ),
      (∀ i j,(a i j : EuclideanSpace ℝ (Fin (m+1))→ℝ)
        =ᵐ[domainMeasure (m+1) Ω] A i j) →
      ∀ (u : H1SpaceOn (m+1) Ω) (F : Fin (m+1)→DerivLp (m+1) 2 Ω)
        (f : Fin (m+1)→EuclideanSpace ℝ (Fin (m+1))→ℝ),
      (∀ i,(F i : EuclideanSpace ℝ (Fin (m+1))→ℝ)
        =ᵐ[domainMeasure (m+1) Ω]
          nativeParityScalarReflection (decide (i=Fin.last m)) (f i)) →
      (∀ V : H10SpaceOn (m+1) Ω,
        interiorVariableCoeffForm (multiplicationCoefficientOperator a) u V =
          ∑ i,⟪F i,derivCoordCLM i V⟫_ℝ) →
      ∀ P : EuclideanSpace ℝ (Fin (m+1)),P (Fin.last m)=0 →
      ∀ R : ℝ,0 < R → ball P R⊆Ω →
      (∀ i j,∀ x∈ball P R,
        ‖A i j x-A i j P‖ ≤ (K : ℝ)*dist x P^(γ : ℝ)) →
      (∀ i,∀ y∈{y : EuclideanSpace ℝ (Fin (m+1)) | 0 ≤ y (Fin.last m)}∩ball P R,
        ‖f i y-f i P‖ ≤ (M : ℝ)*dist y P^(γ : ℝ)) →
      (∀ i j,‖A i j P‖ ≤ Λ) →
      (∀ ξ : Fin (m+1)→ℝ,
        α*∑ i,ξ i*ξ i ≤ ∑ i,∑ j,A i j P*ξ j*ξ i) →
      (∀ i,∀ᵐ x ∂volume.restrict (ball P R),
        ‖wkpCoordinateCLM (singleDerivIndex (m+1) i) u x‖ ≤ B0) →
      ∀ r : ℝ,0 < r → r ≤ R → ∀ i : Fin (m+1),
        (⨍ x in ball P r,‖wkpCoordinateCLM (singleDerivIndex (m+1) i) u x-
          ⨍ y in ball P r,wkpCoordinateCLM (singleDerivIndex (m+1) i) u y‖^2) ≤
        C*(r/R)^(2*(γ : ℝ))*
          ((⨍ x in ball P R,‖wkpCoordinateCLM (singleDerivIndex (m+1) i) u x-
            ⨍ y in ball P R,wkpCoordinateCLM (singleDerivIndex (m+1) i) u y‖^2)+
            R^(2*(γ : ℝ))) := by
  obtain ⟨C,hC,hDecay⟩ :=
    exists_radial_meanSquare_gradient_estimate_of_bounded_gradient
      hq2 hq hα hΛ hB0 (K := K) (M := M) hγ1
  refine ⟨C,hC,?_⟩
  intro Ω hΩ hFinite a A hrep u F f hF hu P hP R hR hsub hA hf hAz hell hbound
  let c : Fin (m+1) → ℝ := fun i => f i P
  let F0 := nativeCenteredReflectedFlux Ω F c
  let f0 : Fin (m+1) → EuclideanSpace ℝ (Fin (m+1)) → ℝ := fun i x =>
    nativeParityScalarReflection (decide (i = Fin.last m)) (f i) x -
      nativeParityScalarReflection (decide (i = Fin.last m)) (fun _ => f i P) x
  have hF0 (i) : (F0 i : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) Ω] f0 i := by
    have hh := nativeCenteredReflectedFlux_ae Ω F
      (fun j => nativeParityScalarReflection (decide (j = Fin.last m)) (f j)) hF c i
    filter_upwards [hh] with x hx
    rw [hx]
    exact congrArg (fun t : ℝ => nativeParityScalarReflection
      (decide (i = Fin.last m)) (f i) x - t)
      (native_reflected_constant_matches_flux_parity c i x).symm
  have hz (i) : f0 i P = 0 :=
    nativeCenteredParityReflection_at_center (decide (i = Fin.last m)) (f i) P hP
  have hf0 (i) : ∀ x ∈ ball P R,
      ‖f0 i x - f0 i P‖ ≤ (M : ℝ) * dist x P ^ (γ : ℝ) := by
    intro x hx
    rw [hz,sub_zero]
    exact nativeCenteredParityReflection_radial
      (decide (i = Fin.last m)) (f i) P hP R M γ (hf i) x hx
  have hu0 := native_divergence_equation_center_reflected_flux Ω hΩ.measurableSet
    a u F c hu
  exact hDecay hΩ a A hrep u F0 f0 hF0 hu0 P R hR hsub hA hf0 hAz hell hbound

end WeightedCalderon.CriticalRegularity
