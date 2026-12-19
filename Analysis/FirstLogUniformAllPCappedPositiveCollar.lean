module
public import FirstLogUniformSingularCappedPositiveCollar
public import FirstLogUniformDegenerateCappedPositiveCollar
public import FirstLogCappedMatrixLoadLift
public import NativeScaleInvariantMetricPositivity
public import NativeMetricLoadLinearity
public import CappedFullNativeStructure
public import CappedRelativeLevelAgreement

/-! Actual ALL-p capped PDE lower-set positivity with FIRST log jets.
The genuine derivative forcing is identified with A times an explicitly bounded
native vector. Positive-metric cutoff energy therefore uses no false global
lower eigenvalue. The actual relative clipped tensor supplies ellipticity only
on the true positive derivative strip. One lower-set threshold precedes every
coefficient, domain, local amplitude, cap and weak state.
Only |b| and ||Db|| on V enter quantitative constants. The genuine mu<=B local
gradient cap remains input. Reuse: attributed first-log actual system, radial
load lift, native metric iteration and coefficient restriction; Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000

theorem exists_first_log_uniform_all_p_capped_positive_collar
    {n : ℕ} [Fact (0 < n)]
    (p θ B J0 J1 : ℝ) (hp : 1 < p) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hJ1 : 0 ≤ J1)
    {q : ENNReal} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < n then SobolevSpace.Inequalities.pStar n 2 else 4 : NNReal))
    {k0 k1 : ℝ} (hθk : θ < k0) (hk0 : -1 ≤ k0) (hkk : k0 < k1) (hk1 : k1 ≤ 1) :
    ∃ η0 : ℝ,0 < η0 ∧
      ∀ {Ω V : Set (EuclideanSpace ℝ (Fin n))}
      (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
      [hV : SobolevSpace.Boundary.C1ExtensionAtlas n V]
      (hVc : IsCompact (closure V)) (hVΩ : closure V ⊆ Ω),
      ∀ (b : EuclideanSpace ℝ (Fin n) → ℝ),ContDiff ℝ ∞ b →
      HasCompactSupport b →
      (∀ x ∈ V,|b x| ≤ J0) → (∀ x ∈ V,‖gradient b x‖ ≤ J1) →
      ∀ μ ε L : ℝ,0 < μ → μ ≤ B → 0 < ε → 1 ≤ L →
      ∀ U : WkpSpaceOn n 1 2 Ω,
      (∀ v : H10SpaceOn n Ω,
        Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v)
          (domainMeasure n Ω) ∧
        (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v x
          ∂domainMeasure n Ω)=0) →
      (∀ᵐ x ∂domainMeasure n V,‖wkpGradientCLM U x‖ ≤ μ) →
      ∃ W : WkpSpaceOn n 2 2 V,
        lowerOrderCLM (by omega : 1 ≤ 2) W =
          restrictCLM hV.isOpen.measurableSet (subset_closure.trans hVΩ) U ∧
        ∀ s : ℝ,|s| ≤ 1 → ∀ k : Fin n,
          ∀ (z : EuclideanSpace ℝ (Fin n)) (R : ℝ),0 < R → R ≤ 1 →
          ball z R ⊆ V →
          volume.real (ball z R ∩ {x |
            wkpBaseCoordinateCLM ((s/μ) • partialDerivCLM k W) x < k1}) ≤ η0*R^n →
          ∀ᵐ x ∂volume.restrict (ball z (R/2)),
            k0 ≤ wkpBaseCoordinateCLM ((s/μ) • partialDerivCLM k W) x := by
  by_cases hp2 : p ≤ 2
  · exact exists_first_log_uniform_singular_capped_positive_collar
      p B J0 J1 hp hp2 hJ1 hq2 hq hk0 hkk hk1
  · exact exists_first_log_uniform_degenerate_capped_positive_collar
      p θ B J0 J1 (le_of_lt (lt_of_not_ge hp2)) hθ hθ1 hJ1 hq2 hq hθk hk0 hkk hk1

end WeightedCalderon.CriticalRegularity
