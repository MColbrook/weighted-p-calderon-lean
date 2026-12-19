module
public import HolderDerivativeComposition
public import UniformOuterHolderGradient
public import LocalContinuousRepresentativeGluing
public import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic

/-! Actual continuous weak-gradient representatives are glued from the true
quantitative local PDE representatives. Open-overlap AE uniqueness transfers
their Holder constants to any actual continuous representative. No global
gradient representative or regularity certificate is supplied.
Attributed Mathlib open-measure uniqueness, PDEAtlas actual Campanato and the
project's independently reviewed countable gluing proofs reused. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal Sobolev InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_holderOnWith_of_open_ae_eq
    {n : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    (O : Set (EuclideanSpace ℝ (Fin n))) (hO : IsOpen O)
    (f g : EuclideanSpace ℝ (Fin n) → Y)
    (hf : ContinuousOn f O) (hg : ContinuousOn g O)
    (hAE : f =ᵐ[volume.restrict O] g) {C a : ℝ≥0}
    (hHolder : HolderOnWith C a g O) : HolderOnWith C a f O := by
  have hEq := Measure.eqOn_open_of_ae_eq (μ := volume) hAE hO hf hg
  apply actual_holderOnWith_of_norm_distance_bound
  intro x hx y hy
  rw [hEq hx,hEq hy]
  simpa only [dist_eq_norm] using hHolder.dist_le hx hy

theorem exists_actual_continuous_gradient_of_holder_PDE
    {n : ℕ} [Fact (0 < n)] {q : ℝ≥0∞} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < n then Inequalities.pStar n 2 else 4 : ℝ≥0))
    {α Λ : ℝ} (hα : 0 < α) (hΛ : 0 ≤ Λ) {K M γ : ℝ≥0}
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (a : Fin n → Fin n → DerivLp n ∞ Ω)
    (A : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hA : ∀ i j,HolderOnWith K γ (A i j) Ω)
    (hrep : ∀ i j,(a i j : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n Ω] A i j)
    (hAbound : ∀ x ∈ Ω,∀ i j,‖A i j x‖ ≤ Λ)
    (hell : ∀ x ∈ Ω,∀ ξ : Fin n → ℝ,
      α*∑ i,ξ i*ξ i ≤ ∑ i,∑ j,A i j x*ξ j*ξ i)
    (u : H1SpaceOn n Ω) (F : Fin n → DerivLp n 2 Ω)
    (f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : ∀ i,HolderOnWith M γ (f i) Ω)
    (hF : ∀ i,(F i : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n Ω] f i)
    (hu : ∀ V : H10SpaceOn n Ω,
      interiorVariableCoeffForm (multiplicationCoefficientOperator a) u V =
        ∑ i,⟪F i,derivCoordCLM i V⟫_ℝ) :
    ∃ G : Fin n → EuclideanSpace ℝ (Fin n) → ℝ,∀ i : Fin n,
      ContinuousOn (G i) Ω ∧
      G i =ᵐ[domainMeasure n Ω] wkpCoordinateCLM (singleDerivIndex n i) u := by
  classical
  obtain ⟨ρ,C,hρ,hρ1,hC,hLocal⟩ :=
    exists_uniform_outer_holder_gradient hq2 hq hα hΛ (K := K) (M := M) hγ0 hγ1
  have hOne (i : Fin n) :
      ∃ Gi : EuclideanSpace ℝ (Fin n) → ℝ,ContinuousOn Gi Ω ∧
        Gi =ᵐ[domainMeasure n Ω] wkpCoordinateCLM (singleDerivIndex n i) u := by
    apply exists_continuous_representative_of_actual_local_representatives
      Ω hΩ (wkpCoordinateCLM (singleDerivIndex n i) u)
    intro x hx
    obtain ⟨r,hr,hrsub⟩ := Metric.isOpen_iff.mp hΩ x hx
    let R := min ρ r
    have hR : 0 < R := lt_min hρ hr
    have hRρ : R ≤ ρ := min_le_left _ _
    have hRsub : ball x R ⊆ Ω := (ball_subset_ball (min_le_right _ _)).trans hrsub
    obtain ⟨g,hg,hgHolder,hgAE⟩ :=
      hLocal hΩ a A hA hrep hAbound hell u F f hf hF hu x R hR hRρ hRsub i
    exact ⟨R/32,g,by positivity,hg,hgAE⟩
  choose G hGCont hGAE using hOne
  exact ⟨G,fun i => ⟨hGCont i,hGAE i⟩⟩

end WeightedCalderon.CriticalRegularity
