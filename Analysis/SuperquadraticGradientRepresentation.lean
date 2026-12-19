module

public import SuperquadraticTestDensity
public import SmoothTestRestriction
public import ClosedPointwiseMultiplier

/-! The constructed local H1 representatives have the actual prescribed
weighted gradient, almost everywhere inside Omega, and vanish outside
Omega. Both facts follow from genuine smooth weighted approximation and
closedness under actual L2 limits. No global bound on a pointwise tensor
multiplier is required for this identification. New bridge: AI
Codex AI; the actual subsequence/closed-constraint proof and
Sobolev restriction operators are reused with attribution in imports. -/

@[expose] public section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

noncomputable section

namespace WeightedCalderon.SuperquadraticSource

open EllipticPdes MeasureTheory Filter Set
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Sobolev Topology Gradient
open SobolevSpace.GraphSpace

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

variable (D : SmoothBoundedDomain (m + 1)) (C : ℝ) (hp : 2 < p) (hC : 0 ≤ C)
    (γ : Space (m + 1) → ℝ) (a : Space (m + 1) → Space (m + 1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (hγnonneg : ∀ᵐ x ∂domainMeasure D.carrier, 0 ≤ γ x)
    (hγC : ∀ᵐ x ∂domainMeasure D.carrier, γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) (domainMeasure D.carrier))

local notation "M" => WeightedCompletion.weightedGradientClosure
  (μ := (volume : Measure (Space (m + 1)))) (Ω := (D.carrier : Set (Space (m + 1))))
  C hp hC γ a hγm hγnonneg hγC ha
local notation "e" => testEmbedding D C hp hC γ a hγm hγnonneg hγC ha

 theorem exists_weighted_test_approximation (z : (M).toSubmodule) :
    ∃ φ : ℕ → SmoothTest D.carrier, Tendsto (fun j => e (φ j)) atTop (𝓝 z) := by
  obtain ⟨w, hw, hlim⟩ := mem_closure_iff_seq_limit.mp
    ((testEmbedding_denseRange D C hp hC γ a hγm hγnonneg hγC ha) z)
  choose φ hφ using hw
  exact ⟨φ, by simpa only [hφ] using hlim⟩

 theorem representative_weighted_gradient
    (V : Set (Space (m + 1))) (hV : IsOpen V)
    (I : (M).toSubmodule →L[ℝ] H¹(V))
    (hi : ∀ φ : SmoothTest D.carrier, I (e φ) = testRestriction D V hV φ)
    (z : (M).toSubmodule) :
    (fun x => tensorSqrt p (γ x) (a x) (wkpGradientCLM (I z) x))
      =ᵐ[volume.restrict ((D.carrier : Set (Space (m + 1))) ∩ V)]
        (z.val : Space (m + 1) → Space (m + 1)) := by
  let ν := volume.restrict ((D.carrier : Set (Space (m + 1))) ∩ V)
  have hνV : ν ≤ SobolevSpace.domainMeasure (m + 1) V :=
    Measure.restrict_mono inter_subset_right le_rfl
  have hνΩ : ν ≤ domainMeasure D.carrier :=
    Measure.restrict_mono inter_subset_left le_rfl
  let ρV : Lp (Space (m + 1)) 2 (SobolevSpace.domainMeasure (m + 1) V) →L[ℝ]
      Lp (Space (m + 1)) 2 ν := Lp.restrictionCLMOfLE hνV
  let ρΩ : Lp (Space (m + 1)) 2 (domainMeasure D.carrier) →L[ℝ]
      Lp (Space (m + 1)) 2 ν := Lp.restrictionCLMOfLE hνΩ
  let G : (M).toSubmodule →L[ℝ] Lp (Space (m + 1)) 2 ν :=
    ρV.comp (wkpGradientCLM.comp I)
  let Z : (M).toSubmodule →L[ℝ] Lp (Space (m + 1)) 2 ν :=
    ρΩ.comp (M).toSubmodule.subtypeL
  have hG (φ : SmoothTest D.carrier) : (G (e φ) : Space (m + 1) → Space (m + 1))
      =ᵐ[ν] gradient (φ : Space (m + 1) → ℝ) := by
    have hr := Lp.restrictionCLMOfLE_apply_ae hνV (wkpGradientCLM (I (e φ)))
    have hb : (wkpGradientCLM (I (e φ)) : Space (m + 1) → Space (m + 1))
        =ᵐ[SobolevSpace.domainMeasure (m + 1) V] gradient (φ : Space (m + 1) → ℝ) := by
      rw [hi]
      exact testRestrictionFun_gradient D V φ
    exact hr.trans (hb.filter_mono (ae_mono hνV))
  have hZ (φ : SmoothTest D.carrier) : (Z (e φ) : Space (m + 1) → Space (m + 1))
      =ᵐ[ν] fun x => tensorSqrt p (γ x) (a x) (gradient (φ : Space (m + 1) → ℝ) x) := by
    have hr := Lp.restrictionCLMOfLE_apply_ae hνΩ (e φ).val
    exact hr.trans ((coeFn_testEmbedding D C hp hC γ a hγm hγnonneg hγC ha φ).filter_mono (ae_mono hνΩ))
  obtain ⟨φ,hφ⟩ := exists_weighted_test_approximation D C hp hC γ a hγm hγnonneg hγC ha z
  have hrel (j : ℕ) :
      (fun x => tensorSqrt p (γ x) (a x) (G (e (φ j)) x)) =ᵐ[ν]
        (Z (e (φ j)) : Space (m + 1) → Space (m + 1)) := by
    filter_upwards [hG (φ j), hZ (φ j)] with x hg hz
    exact (congrArg (tensorSqrt p (γ x) (a x)) hg).trans hz.symm
  have hclosed := PointwiseClosed.ae_multiplier_of_tendsto_Lp
    (fun x => tensorSqrt p (γ x) (a x))
    (fun j => G (e (φ j))) (fun j => Z (e (φ j))) (G z) (Z z)
    (G.continuous.continuousAt.tendsto.comp hφ)
    (Z.continuous.continuousAt.tendsto.comp hφ) hrel
  have hg := Lp.restrictionCLMOfLE_apply_ae hνV (wkpGradientCLM (I z))
  have hz := Lp.restrictionCLMOfLE_apply_ae hνΩ z.val
  filter_upwards [hclosed, hg, hz] with x hc hgx hzx
  exact (congrArg (tensorSqrt p (γ x) (a x)) hgx).symm.trans (hc.trans hzx)

 theorem representative_zero_outside
    (V : Set (Space (m + 1))) (hV : IsOpen V)
    (I : (M).toSubmodule →L[ℝ] H¹(V))
    (hi : ∀ φ : SmoothTest D.carrier, I (e φ) = testRestriction D V hV φ)
    (z : (M).toSubmodule) :
    ∀ᵐ x ∂SobolevSpace.domainMeasure (m + 1) V,
      x ∉ D.carrier → wkpBaseCoordinateCLM (I z) x = 0 := by
  obtain ⟨φ,hφ⟩ := exists_weighted_test_approximation D C hp hC γ a hγm hγnonneg hγC ha z
  let B := wkpBaseCoordinateCLM.comp I
  have hb (j : ℕ) : ∀ᵐ x ∂SobolevSpace.domainMeasure (m + 1) V,
      x ∈ (D.carrier : Set (Space (m + 1)))ᶜ → (B (e (φ j))) x = 0 := by
    have hbase : (B (e (φ j)) : Space (m + 1) → ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m + 1) V] (φ j : Space (m + 1) → ℝ) := by
      change (wkpBaseCoordinateCLM (I (e (φ j))) : Space (m + 1) → ℝ) =ᵐ[_] _
      rw [hi]
      exact testRestrictionFun_base D V (φ j)
    filter_upwards [hbase] with x hx hxo
    exact hx.trans (image_eq_zero_of_notMem_tsupport (fun hs => hxo ((φ j).tsupport_subset hs)))
  exact PointwiseClosed.ae_zero_on_set_of_tendsto_Lp (D.carrier : Set (Space (m + 1)))ᶜ
    (fun j => B (e (φ j))) (B z) (B.continuous.continuousAt.tendsto.comp hφ) hb

end WeightedCalderon.SuperquadraticSource

end
