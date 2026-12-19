module
public import ExteriorWeightedGradientEnergy
public import CappedWeightedSobolevGain

/-! True global zero-trace Sobolev gain for the exterior half-power graphs.
The zero-boundary Sobolev constant is chosen before all regularizations,
powers, states and transition parameters. Genuine actual H10 graphs, true
weak chain rows and the proved weak-Hessian derivative energy supply the
Sobolev bound from the retained relative energy. No Sobolev estimate or
unknown gradient band is a premise. The later source constructor supplies
these actual graphs and the already proved integrability from its PDE.
Reuse PDEAtlas Team Apache-2.0 uniform zero-boundary Sobolev and Mathlib L2
norm/integral identity; new assembly Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.CriticalRegularity
open scoped ENNReal NNReal Sobolev ContDiff InnerProductSpace RealInnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 200000

 theorem exists_global_exterior_weighted_sobolev_bound {n : ℕ} {Ω : Set (Space n)}
    (hn : 0 < n) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {q : ENNReal} (hq2 : 2 ≤ q)
    (hq : q ≤ (if 2 < n then SobolevSpace.Inequalities.pStar n 2 else 4 : NNReal)) :
    ∃ C : ℝ,0 < C ∧ ∀ D : ℝ,0 < D →
      (∀ t : ℝ,0 ≤ deriv Real.smoothTransition t ∧ deriv Real.smoothTransition t ≤ D) →
      ∀ p ε L A r τ : ℝ,1 < p → 0 < ε → 0 < L → 0 ≤ A → 0 ≤ r → 0 < τ →
      ∀ (W : WkpSpaceOn n 2 2 Ω) (G : Fin n → H10SpaceOn n Ω),
      (∀ᵐ x ∂SobolevSpace.domainMeasure n Ω,∀ j k,
        wkpCoordinateCLM (singleDerivIndex n k) (G j).val x=
          fderiv ℝ (nativeExteriorFlux A (cappedWeightedPowerMap p ε L r τ : Space n → Space n))
            (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
              (wkpGradientCLM (partialDerivCLM k W) x) j) →
      Integrable (exteriorRelativeQuadraticEnergy p ε L A r τ W) (SobolevSpace.domainMeasure n Ω) →
      (∀ i,MemLp (baseCoordCLM (G i)) q (SobolevSpace.domainMeasure n Ω)) ∧
      (∑ i : Fin n,((eLpNorm (baseCoordCLM (G i)) q (SobolevSpace.domainMeasure n Ω)).toReal)^2) ≤
        C^2*(2*(cappedPowerFactor p r)^2+4*D*(A+1))*
          (∫ x,exteriorRelativeQuadraticEnergy p ε L A r τ W x ∂SobolevSpace.domainMeasure n Ω) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨C,hC,hSob⟩ := exists_uniform_eLpNorm_le_gradient_on_subdomains hΩb hnr hq2 hq
  refine ⟨C,hC,?_⟩
  intro D hD hd p ε L A r τ hp hε hL hA hr hτ W G hDG hE
  have hmem (i : Fin n) : MemLp (baseCoordCLM (G i)) q (SobolevSpace.domainMeasure n Ω) :=
    (hSob Ω hΩ Subset.rfl (G i)).1
  have hnorm (i : Fin n) :
      (eLpNorm (baseCoordCLM (G i)) q (SobolevSpace.domainMeasure n Ω)).toReal ≤
        C*‖wkpGradientCLM (G i).val‖ := by
    have hb := (hSob Ω hΩ Subset.rfl (G i)).2
    have hh := (ENNReal.toReal_le_toReal (hmem i).eLpNorm_ne_top ENNReal.ofReal_ne_top).mpr hb
    simpa only [ENNReal.toReal_ofReal (mul_nonneg hC.le (norm_nonneg _))] using hh
  have hnormsum : (∑ i : Fin n,((eLpNorm (baseCoordCLM (G i)) q (SobolevSpace.domainMeasure n Ω)).toReal)^2) ≤
      C^2*(∑ i : Fin n,‖wkpGradientCLM (G i).val‖^2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i hi => by simpa only [mul_pow] using pow_le_pow_left₀ ENNReal.toReal_nonneg (hnorm i) 2)
  have hgradint (i : Fin n) : Integrable (fun x => ‖wkpGradientCLM (G i).val x‖^2)
      (SobolevSpace.domainMeasure n Ω) := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
      (Lp.memLp (wkpGradientCLM (G i).val)).integrable_norm_rpow
        (by norm_num : (2 : ENNReal) ≠ 0) (by norm_num : (2 : ENNReal) ≠ ⊤)
  have hsumint := integrable_finsetSum Finset.univ (fun i hi => hgradint i)
  have hpoint := exterior_weighted_graph_gradient_energy_ae D hD hd p ε L A r τ hp hε hL hA hr hτ W G hDG
  have hmono := integral_mono_ae hsumint
    (hE.const_mul (2*(cappedPowerFactor p r)^2+4*D*(A+1))) hpoint
  rw [integral_const_mul] at hmono
  have hnormeq : (∑ i : Fin n,‖wkpGradientCLM (G i).val‖^2)=
      ∫ x,∑ i : Fin n,‖wkpGradientCLM (G i).val x‖^2 ∂SobolevSpace.domainMeasure n Ω := by
    rw [integral_finsetSum Finset.univ (fun i hi => hgradint i)]
    exact Finset.sum_congr rfl (fun i hi => real_L2_norm_sq_integral _ _)
  rw [hnormeq] at hnormsum
  refine ⟨hmem,?_⟩
  exact (hnormsum.trans (mul_le_mul_of_nonneg_left hmono (sq_nonneg C))).trans_eq (by ring)

end WeightedCalderon.Extension
