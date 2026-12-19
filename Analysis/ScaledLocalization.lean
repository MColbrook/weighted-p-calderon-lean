module

public import QuantitativeLocalization
public import ScaledH2Estimate

/-!
# Uniform scaled H2 after actual interior localization

A genuine H1 interior solution is localized using an actual compact cutoff.
The forcing and zero-trace norm budgets are proved from coefficient bounds;
they are then passed to the actual h-scaled H2 theorem. All constants here
are independent of h when the displayed coefficient and data caps are.
Author: Codex AI. Analytic foundations attributed in
QuantitativeLocalization and UniformH2Budget to PDEAtlas Team, Apache-2.0.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev Distributions
open SobolevSpace SobolevSpace.GraphSpace

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

set_option backward.isDefEq.respectTransparency false

theorem exists_interior_h2_scaled_localized
    (hΩ : IsOpen Ω) (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1)
    (A : Fin n → Fin n → W^{1,∞}(ℝ^n))
    (a : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (C : Fin n → Fin n → NNReal) (ha : ∀ i j, LipschitzWith (C i j) (a i j))
    (hrep : ∀ i j, (wkpBaseCoordinateCLM (A i j) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] a i j)
    {alpha : ℝ} (halpha : 0 < alpha)
    (hEll : AEUniformlyElliptic (fun i j ↦ wkpBaseCoordinateCLM (A i j)) alpha)
    (f : DerivLp n 2 Ω) (u : H¹(Ω))
    (hu : IsInteriorWeakDivergenceSolution
      (fun i j ↦ restrictDerivLp (subset_univ Ω) (wkpBaseCoordinateCLM (A i j))) f u)
    (ρ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) (hρΩ : tsupport ρ.toFun ⊆ Ω)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) (hηΩ : tsupport η.toFun ⊆ Ω)
    (V : Set (EuclideanSpace ℝ (Fin n))) (hV : MeasurableSet V) (hηone : ∀ x ∈ V, η.toFun x = 1)
    (K L Q P D : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L) (hQ : 0 ≤ Q) (hP : 0 ≤ P) (hD : 0 ≤ D)
    (hAK : ∀ i j, ‖wkpBaseCoordinateCLM (A i j)‖ ≤ K)
    (hCL : ∀ i j, (C i j : ℝ) ≤ L / h) (hAD : ∀ i j, ‖A i j‖ ≤ D / h)
    (hηQ : ‖testFunctionLpTop (n := n) (Ω := univ) η‖ ≤ Q)
    (hdηP : ∀ i, ‖partialTestFunctionLpTop (n := n) (Ω := univ) η i‖ ≤ P)
    (F M : ℝ) (hF : 0 ≤ F) (hM : 0 ≤ M) (hf : ‖f‖ ≤ F / h ^ 2) (huBound : h * ‖u‖ ≤ M) :
    ∃ W : WkpSpaceOn n 2 2 V,
      baseRepresentative W =ᵐ[domainMeasure n V]
        baseRepresentative (ZeroTrace.zeroExtendH10 hΩ.measurableSet (cutoffH1ToH10 hΩ ρ hρΩ u)) ∧
      h ^ 2 * ‖W‖ ≤ uniformH2FullConstant n K L Q P alpha *
        (‖testFunctionLpTop (n := n) (Ω := Ω) ρ‖ * F + cutoffForcingConstant hΩ ρ * D * M +
          ‖cutoffH1ToH10 hΩ ρ hρΩ‖ * M) := by
  let AR : Fin n → Fin n → W^{1,∞}(Ω) := fun i j ↦ restrictCLM hΩ.measurableSet (subset_univ Ω) (A i j)
  have hAR (i j : Fin n) : ‖AR i j‖ ≤ D / h :=
    (norm_restrictCLM_apply_le hΩ.measurableSet (subset_univ Ω) (A i j)).trans (hAD i j)
  have hbase (i j : Fin n) : (AR i j : WkpAmbientOn n 1 ∞ Ω) (baseIndex n 1) =
      restrictDerivLp (subset_univ Ω) (wkpBaseCoordinateCLM (A i j)) := by
    exact wkpBaseCoordinateCLM_restrictCLM hΩ.measurableSet (subset_univ Ω) (A i j)
  have hu' : IsInteriorWeakDivergenceSolution
      (fun i j ↦ (AR i j : WkpAmbientOn n 1 ∞ Ω) (baseIndex n 1)) f u := by
    simpa only [hbase] using hu
  obtain ⟨g, hg, hgnorm⟩ := exists_localized_principal_solution_with_norm hΩ AR u f hu' ρ hρΩ
    (D / h) (div_nonneg hD hh.le) hAR
  let F₀ := ‖testFunctionLpTop (n := n) (Ω := Ω) ρ‖ * F + cutoffForcingConstant hΩ ρ * D * M
  let M₀ := ‖cutoffH1ToH10 hΩ ρ hρΩ‖ * M
  have hF₀ : 0 ≤ F₀ := add_nonneg (mul_nonneg (norm_nonneg _) hF)
    (mul_nonneg (mul_nonneg (cutoffForcingConstant_nonneg hΩ ρ) hD) hM)
  have hM₀ : 0 ≤ M₀ := mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) hM
  have huDiv : ‖u‖ ≤ M / h := (le_div_iff₀ hh).mpr (by nlinarith only [huBound])
  have hgBound : ‖g‖ ≤ F₀ / h ^ 2 := by
    calc
      _ ≤ ‖testFunctionLpTop (n := n) (Ω := Ω) ρ‖ * (F / h ^ 2) +
          cutoffForcingConstant hΩ ρ * (D / h) * (M / h) := hgnorm.trans (by
        have hc := cutoffForcingConstant_nonneg hΩ ρ
        gcongr)
      _ = _ := by dsimp [F₀]; field_simp [hh.ne'] <;> ring
  have hwBound : ‖cutoffH1ToH10 hΩ ρ hρΩ u‖ ≤ M₀ / h := by
    calc
      _ ≤ ‖cutoffH1ToH10 hΩ ρ hρΩ‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖cutoffH1ToH10 hΩ ρ hρΩ‖ * (M / h) :=
        mul_le_mul_of_nonneg_left huDiv (ContinuousLinearMap.opNorm_nonneg _)
      _ = _ := by dsimp [M₀]; ring
  have hgw : PDE.Analysis.Variational.IsWeakSolution
      (variableCoeffForm (multiplicationCoefficientOperator
        (fun i j ↦ restrictDerivLp (subset_univ Ω) (wkpBaseCoordinateCLM (A i j)))))
      (loadFunctional g) (cutoffH1ToH10 hΩ ρ hρΩ u) := by
    apply (isWeakSolution_iff_isWeakDivergenceSolution hΩ _ g _).2
    simpa only [hbase] using hg
  obtain ⟨W, hb, _, hn⟩ := exists_zeroTrace_local_h2_scaled_norm hΩ h hh hh1
    (fun i j ↦ wkpBaseCoordinateCLM (A i j)) a C ha hrep halpha hEll g (cutoffH1ToH10 hΩ ρ hρΩ u)
    hgw η hηΩ V hV hηone K L Q P hK hL hQ hP hAK hCL hηQ hdηP F₀ M₀ hF₀ hM₀ hgBound hwBound
  exact ⟨W, hb, hn⟩

/-- The locally improved representative is the original state wherever
both cutoffs equal one; this is an actual AE value identity. -/
theorem zeroExtend_cutoff_base_ae_on
    (hΩ : IsOpen Ω) (u : H¹(Ω))
    (ρ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) (hρΩ : tsupport ρ.toFun ⊆ Ω)
    (V : Set (EuclideanSpace ℝ (Fin n))) (hV : MeasurableSet V) (hsub : V ⊆ Ω)
    (hρone : ∀ x ∈ V, ρ.toFun x = 1) :
    baseRepresentative (ZeroTrace.zeroExtendH10 hΩ.measurableSet (cutoffH1ToH10 hΩ ρ hρΩ u))
      =ᵐ[domainMeasure n V] baseRepresentative u := by
  let w := cutoffH1ToH10 hΩ ρ hρΩ u
  have hw : baseRepresentative (w : H¹(Ω)) =ᵐ[domainMeasure n Ω]
      fun x ↦ ρ.toFun x * baseRepresentative u x := by
    change (baseCoordCLM w : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω] _
    rw [baseCoordCLM_cutoffH1ToH10 hΩ ρ hρΩ u]
    filter_upwards [Lp.coeFn_lpSMul (r := (2 : ENNReal))
      (testFunctionLpTop (n := n) (Ω := Ω) ρ) (wkpBaseCoordinateCLM u),
      testFunctionLpTop_apply_ae (n := n) (Ω := Ω) ρ] with x hx hy
    rw [hx, Pi.smul_apply', smul_eq_mul, hy]
    rfl
  have hz := ZeroTrace.zeroExtendH10_coordinate_apply_ae hΩ.measurableSet w (baseIndex n 1)
  filter_upwards [ae_mono (Measure.restrict_le_self) hz,
    ae_mono (domainMeasure_le hsub) hw, ae_restrict_mem hV] with x hx hy hxV
  change ((ZeroTrace.zeroExtendH10 hΩ.measurableSet w : WkpAmbientOn n 1 2 univ)
    (baseIndex n 1) : EuclideanSpace ℝ (Fin n) → ℝ) x = _
  rw [hx, Set.indicator_of_mem (hsub hxV)]
  change baseRepresentative (w : H¹(Ω)) x = _
  rw [hy, hρone x hxV, one_mul]
end WeightedCalderon.Friedrichs
