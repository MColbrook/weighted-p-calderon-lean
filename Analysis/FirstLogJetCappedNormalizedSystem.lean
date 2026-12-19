module
public import CappedFirstLogDivergenceEquation
public import FirstLogJetNormalizedDivergenceLoad
public import LocalLogBudgetUniformExponentialCoefficient
public import WeightedCappedWeakRestriction
public import CappedWeightedH2
public import CappedNormalizedNativeIdentity
public import NativeEquationScaling

/-! The TRUE weighted capped H1 PDE constructs its actual H2 restriction and
ALL differentiated divergence equations. Constants for the actual relative
clipped matrix and normalized vector loads precede EVERY logarithm/domain/state.
Only |b| and ||Db|| on the actual local domain enter these constants; no common
Hessian, higher log jet, ambient family extension or regularity certificate.
The original sigma and both p regimes are retained. Codex AI; actual native H2,
weak restriction, flux chain/Leibniz, true divergence-free differentiation and
pinned PDEAtlas/Mathlib constitutive/Lp proofs reused with attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_first_log_jet_uniform_actual_capped_divergence_system
    {n : ℕ} (p θ B J0 J1 : ℝ)
    (hp : 1 < p) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hJ1 : 0 ≤ J1) :
    ∃ α Λ M α0 : ℝ,0 < α ∧ 0 ≤ Λ ∧ 0 ≤ M ∧ 0 < α0 ∧
      ∀ {Ω V : Set (EuclideanSpace ℝ (Fin n))}
      (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hV : IsOpen V)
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
      ∃ (W : WkpSpaceOn n 2 2 V)
        (A D : Fin n → Fin n → DerivLp n ∞ V)
        (F : Fin n → Fin n → DerivLp n 2 V),
        lowerOrderCLM (by omega : 1 ≤ 2) W =
          restrictCLM hV.measurableSet
            (subset_closure.trans hVΩ) U ∧
        (∀ i j,(A i j : EuclideanSpace ℝ (Fin n) → ℝ)
          =ᵐ[domainMeasure n V] fun x => Real.exp (b x)*
            jacobianMatrix (cappedScaleNormalizedFlux p μ ε L)
              (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) i j) ∧
        (∀ i j,(D i j : EuclideanSpace ℝ (Fin n) → ℝ)
          =ᵐ[domainMeasure n V] fun x => Real.exp (b x)*
            cappedRelativeLevelMatrixEntry p μ ε L θ α0
              (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) i j) ∧
        (∀ i j,‖D i j‖ ≤ Λ) ∧ AEUniformlyElliptic D α ∧
        (∀ k i,(F k i : EuclideanSpace ℝ (Fin n) → ℝ)
          =ᵐ[domainMeasure n V] fun x => Real.exp (b x)*gradient b x k*
            ((((ε+μ^2)^((p-2)/2))⁻¹ • cappedRegularizedFlux p 1 ε L
              (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)) i)) ∧
        (∀ k i,∀ᵐ x ∂domainMeasure n V,‖F k i x‖ ≤ M*μ) ∧
        (∀ k,∀ v : H10SpaceOn n V,
          interiorVariableCoeffForm (multiplicationCoefficientOperator A)
            (partialDerivCLM k W) v = -(∑ i,⟪F k i,derivCoordCLM i v⟫_ℝ)) ∧
        ∀ s : ℝ,|s| ≤ 1 → ∀ k : Fin n,
          (∀ v : H10SpaceOn n V,
            interiorVariableCoeffForm (multiplicationCoefficientOperator A)
              ((s/μ) • partialDerivCLM k W) v =
                -(∑ i,⟪(s/μ) • F k i,derivCoordCLM i v⟫_ℝ)) ∧
          (∀ᵐ x ∂domainMeasure n V,
            |wkpBaseCoordinateCLM ((s/μ) • partialDerivCLM k W) x| ≤ 1) ∧
          ∀ i,∀ᵐ x ∂domainMeasure n V,‖((s/μ) • F k i) x‖ ≤ M := by
  obtain ⟨M,hM,hLoads⟩ :=
    exists_first_log_jet_uniform_normalized_capped_divergence_load p B J0 J1 hp hJ1
  obtain ⟨α,Λ,α0,hα,hΛ,hα0,hMatrices⟩ :=
    exists_local_log_budget_uniform_weighted_relative_capped_level_coefficients
      p θ B J0 hp hθ hθ1
  refine ⟨α,Λ,M,α0,hα,hΛ,hM,hα0,?_⟩
  intro Ω V hΩ hΩb hV hVc hVΩ b hb hbc hb0 hb1 μ ε L hμ hμB hε hL U hweak hcap
  have hsub : V ⊆ Ω := subset_closure.trans hVΩ
  have hVb : Bornology.IsBounded V := hVc.isBounded.subset subset_closure
  have hLp : 0 < L := zero_lt_one.trans_le hL
  obtain ⟨K,hK,hReg⟩ := exists_weighted_capped_interior_H2_constant
    hΩ hΩb hV hVc hVΩ p ε L hp hε hLp
  obtain ⟨_,W,_,hW,_,_⟩ := hReg b hb hbc U hweak
  have hgrad : (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      =ᵐ[domainMeasure n V] wkpGradientCLM U := by
    rw [hW]
    exact wkpGradientCLM_restrictCLM_ae hV.measurableSet hsub U
  have hcapW : ∀ᵐ x ∂domainMeasure n V,
      ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x‖ ≤ μ := by
    filter_upwards [hgrad,hcap] with x hx hcx
    simpa only [hx] using hcx
  have hWeakW := actual_weighted_capped_weak_equation_restrict
    hΩ hV hsub p ε L hp hε hLp b hb hbc U (fun v => (hweak v).2)
      (lowerOrderCLM (by omega : 1 ≤ 2) W) hW
  obtain ⟨_,_,C,_,_,hC,_,_⟩ := exists_actual_capped_weighted_coefficients
    p ε L hp hε hLp b hb hbc W
  let r := ((ε+μ^2)^((p-2)/2))⁻¹
  let A : Fin n → Fin n → DerivLp n ∞ V := fun i j => r • C i j
  have hARaw (i j : Fin n) :
      (A i j : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
        fun x => (r*Real.exp (b x))*jacobianMatrix (cappedRegularizedFlux p 1 ε L)
          (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) i j := by
    filter_upwards [Lp.coeFn_smul r (C i j),hC i j] with x hx hcx
    change A i j x = _ at hx ⊢
    rw [hx]
    change r*C i j x = _
    rw [hcx]
    ring
  have hA := native_scaled_capped_coefficients_normalized_jacobian_ae
    p μ ε L hε hLp (fun x => Real.exp (b x))
    (fun x => wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) C hC
  obtain ⟨F,hF,hFbound⟩ := hLoads V hV hVb b hb hb0 hb1
    μ ε L hμ hμB hε hL
    (fun x => wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
    (Lp.memLp (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W))).aestronglyMeasurable
    hcapW
  have hEq := actual_capped_weighted_first_log_divergence_equation
    hV hVb p ε L hp hε hLp b hb hbc W hWeakW r A hARaw F hF
  obtain ⟨D,hD,hDnorm,hDell⟩ := hMatrices b hb.continuous hV hb0
    μ ε L hμ hμB hε hL
    (fun x => wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
    (Lp.memLp (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W))).aestronglyMeasurable
  refine ⟨W,A,D,F,hW,hA,hD,hDnorm,hDell,hF,hFbound,hEq,?_⟩
  intro s hs k
  refine ⟨?_,native_signed_partial_normalized_bound W μ s hμ hs hcapW k,?_⟩
  · intro v
    rw [map_smul,smul_apply,hEq k v]
    simp only [real_inner_smul_left,smul_eq_mul,←Finset.mul_sum]
    ring
  · intro i
    exact native_signed_load_normalized_bound (F k i) μ s M hμ hs (hFbound k i)

end WeightedCalderon.CriticalRegularity
