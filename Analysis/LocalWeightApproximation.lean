module

public import FiniteApproximationTheorem
public import SourceExtension
public import WeakProblem

/-!
# Finite approximation for the original local smooth positive weight

This closes the source entry step (lines 659--669): local smoothness and
positivity near the prescribed compact set produce an actual compact
logarithm, and the final all-order residual bounds use the original
weight's actual nonlinear flux and divergence on that compact set.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open Set Filter
open WeightedCalderon.WeakProblem
open scoped ContDiff

noncomputable section

variable {ι : Type} [Fintype ι]

def physicalWeightNormalizedResidual (p h : ℝ) (a b : ι)
    (weight ell theta : EuclideanSpace ℝ ι → ℝ) (W : EuclideanSpace ℝ ι × ℝ → ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  h ^ p * (weight x)⁻¹ * Real.exp (-((p - 1) * approximationExponent h a ell x)) *
    euclideanDivergence (fun y => flux p (weight y) (gradient (approximationWave h a b ell theta W) y)) x

theorem euclideanDivergence_eq_of_eventuallyEq
    (F G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι)
    (heq : F =ᶠ[nhds x] G) : euclideanDivergence F x = euclideanDivergence G x := by
  unfold euclideanDivergence
  apply Finset.sum_congr rfl
  intro i hi
  have hcomponent : (fun y => F y i) =ᶠ[nhds x] fun y => G y i :=
    heq.mono (fun y hy => congrArg (fun z : EuclideanSpace ℝ ι => z i) hy)
  have hD := (hcomponent.fderiv (𝕜 := ℝ)).eq_of_nhds
  exact congrArg (fun D : EuclideanSpace ℝ ι →L[ℝ] ℝ => D (EuclideanSpace.basisFun ι ℝ i)) hD

theorem physicalWeightNormalizedResidual_eq_on (p h : ℝ) (a b : ι)
    (weight logWeight ell theta : EuclideanSpace ℝ ι → ℝ) (W : EuclideanSpace ℝ ι × ℝ → ℝ)
    (V : Set (EuclideanSpace ℝ ι)) (hV : IsOpen V)
    (hweight : ∀ x ∈ V, Real.exp (logWeight x) = weight x) :
    EqOn (physicalWeightNormalizedResidual p h a b weight ell theta W)
      (physicalNormalizedResidual p h a b logWeight ell theta W) V := by
  intro x hx
  have hflux : (fun y => flux p (weight y) (gradient (approximationWave h a b ell theta W) y)) =ᶠ[nhds x]
      fun y => flux p (Real.exp (logWeight y)) (gradient (approximationWave h a b ell theta W) y) := by
    filter_upwards [hV.mem_nhds hx] with y hy
    rw [hweight y hy]
  have hdiv := euclideanDivergence_eq_of_eventuallyEq _ _ x hflux
  unfold physicalWeightNormalizedResidual physicalNormalizedResidual
  rw [hdiv, ← hweight x hx]
  simp only [Real.exp_neg]

theorem physicalWeightNormalizedResidual_eventuallyEq (p h : ℝ) (a b : ι)
    (weight logWeight ell theta : EuclideanSpace ℝ ι → ℝ) (W : EuclideanSpace ℝ ι × ℝ → ℝ)
    (V : Set (EuclideanSpace ℝ ι)) (hV : IsOpen V)
    (hweight : ∀ x ∈ V, Real.exp (logWeight x) = weight x)
    (x : EuclideanSpace ℝ ι) (hx : x ∈ V) :
    physicalWeightNormalizedResidual p h a b weight ell theta W =ᶠ[nhds x]
      physicalNormalizedResidual p h a b logWeight ell theta W := by
  filter_upwards [hV.mem_nhds hx] with y hy
  exact physicalWeightNormalizedResidual_eq_on p h a b weight logWeight ell theta W V hV hweight hy

theorem exists_smoothPositiveWeight_compact_log_extension {n : ℕ}
    (Ω : TopologicalSpace.Opens (Space n)) (γ : Space n → ℝ) (hγ : SmoothPositiveWeight Ω γ)
    (K : Set (Space n)) (hK : IsCompact K) (hKΩ : K ⊆ closure (Ω : Set (Space n))) :
    ∃ (b : Space n → ℝ) (V : Set (Space n)), ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧
      IsOpen V ∧ K ⊆ V ∧ ∀ x ∈ V, Real.exp (b x) = γ x := by
  obtain ⟨⟨U, hΩU, hγU⟩, hγpos⟩ := hγ
  let O : Set (Space n) := (U : Set (Space n)) ∩ γ ⁻¹' Ioi (0 : ℝ)
  have hO : IsOpen O := hγU.continuousOn.isOpen_inter_preimage U.isOpen isOpen_Ioi
  have hKO : K ⊆ O := fun x hx => ⟨hΩU (hKΩ hx), hγpos x (hKΩ hx)⟩
  obtain ⟨b, V, hb, hbc, hbs, hV, hKV, hVO, hEq, _, _⟩ :=
    Extension.exists_compact_log_extension K O hK hO hKO γ
      (hγU.mono inter_subset_left) (fun x hx => hx.2)
  exact ⟨b, V, hb, hbc, hV, hKV, hEq⟩

theorem exists_finite_approximation_original_weight {n : ℕ}
    (p : ℝ) (hp : 1 < p) (a b : Fin n) (hab : a ≠ b)
    (Ω : TopologicalSpace.Opens (Space n)) (γ : Space n → ℝ) (hγ : SmoothPositiveWeight Ω γ)
    (K : Set (Space n)) (hK : IsCompact K) (hKΩ : K ⊆ closure (Ω : Set (Space n))) (M : ℕ) :
    ∃ (logWeight : Space n → ℝ) (V : Set (Space n))
      (d : SmoothProfileCoefficients (Fin n) (profilePeriod p)) (ε : ℝ),
      ContDiff ℝ ∞ logWeight ∧ HasCompactSupport logWeight ∧ IsOpen V ∧ K ⊆ V ∧
      (∀ x ∈ V, Real.exp (logWeight x) = γ x) ∧ 0 < ε ∧
      let ell := finiteAmplitudeFamily d.ell M
      let theta := finiteAmplitudeFamily d.theta M
      let W := finiteProfileFamily p hp d.corrector M
      (∀ h : ℝ, 0 < h → h < ε → ∀ x ∈ K,
        profileCutoffRadius p < ‖physicalNormalizedGradient h a b (amplitudeFamilyAt ell h)
          (amplitudeFamilyAt theta h) (profileFamilyAt W h) x‖) ∧
      ∀ r : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h < ε → ∀ k ≤ r,
        ∀ is : Fin k → Fin n, ∀ x ∈ K,
          |h ^ k * iteratedCoordinateDerivative (List.ofFn is)
            (physicalWeightNormalizedResidual p h a b γ (amplitudeFamilyAt ell h)
              (amplitudeFamilyAt theta h) (profileFamilyAt W h)) x| ≤ C * h ^ (M + 1) := by
  obtain ⟨logWeight, V, hlog, hlogc, hV, hKV, hEq⟩ :=
    exists_smoothPositiveWeight_compact_log_extension Ω γ hγ K hK hKΩ
  obtain ⟨d, ε, hε, hn, hbound⟩ :=
    exists_finite_approximation_scaled_derivative_estimates p hp a b hab logWeight hlog K hK M
  refine ⟨logWeight, V, d, ε, hlog, hlogc, hV, hKV, hEq, hε, hn, fun r => ?_⟩
  obtain ⟨C, hC, hCbound⟩ := hbound r
  refine ⟨C, hC, fun h hh hsmall k hk is x hx => ?_⟩
  have hlocal := physicalWeightNormalizedResidual_eventuallyEq p h a b γ logWeight
    (amplitudeFamilyAt (finiteAmplitudeFamily d.ell M) h)
    (amplitudeFamilyAt (finiteAmplitudeFamily d.theta M) h)
    (profileFamilyAt (finiteProfileFamily p hp d.corrector M) h) V hV hEq x (hKV hx)
  have hD := (iteratedCoordinateDerivative_congr_of_eventuallyEq (List.ofFn is) _ _ x hlocal).eq_of_nhds
  rw [hD]
  exact hCbound h hh hsmall k hk is x hx

end

end WeightedCalderon.Profile
