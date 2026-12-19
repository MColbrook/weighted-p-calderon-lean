module

public import NativeSuperlevelSobolev

/-!
# Actual cutoff Sobolev gain from its true gradient energy

The genuine uniform zero-boundary Sobolev theorem constructs the higher
Lq class of a native compact cutoff. Exact gradient cutoff algebra then
transfers an actual lower-order energy bound to its true higher norm.
The Sobolev constant precedes all states, cutoffs and energy budgets.
This generic bridge is applied to the source PDE's proved superlevel
energy, not inserted as a desired analytic assumption in that source.
Reuse: PDEAtlas Team Apache-2.0 uniform zero-boundary Sobolev theorem and
native cutoff product rule; the checked coefficient-changed assembly.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev Distributions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

theorem exists_uniform_native_cutoff_sobolev_from_gradient_energy {n : ℕ} [Fact (0 < n)]
    {W : Set (EuclideanSpace ℝ (Fin n))} (hWb : Bornology.IsBounded W)
    {q : ENNReal} (hq2 : 2 ≤ q)
    (hq : q ≤ (if 2 < n then SobolevSpace.Inequalities.pStar n 2 else 4 : NNReal)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (V : Set (EuclideanSpace ℝ (Fin n))) [hV : SobolevSpace.Boundary.C1ExtensionAtlas n V],
      V ⊆ W → ∀ (T : WkpSpaceOn n 1 2 V)
      (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ)) (hη : tsupport η.toFun ⊆ V)
      (α A B : ℝ),
      (α^2 * ∑ i : Fin n, ‖(testFunctionLpTop (Ω := V) η •
        wkpCoordinateCLM (singleDerivIndex n i) T : DerivLp n 2 V)‖^2 ≤
        A*‖wkpBaseCoordinateCLM T‖^2+B*‖wkpBaseCoordinateCLM T‖) →
      let v := cutoffH1ToH10 hV.isOpen η hη T
      MemLp (baseRepresentative (v : WkpSpaceOn n 1 2 V)) q (domainMeasure n V) ∧
      α^2 * (eLpNorm (baseRepresentative (v : WkpSpaceOn n 1 2 V)) q (domainMeasure n V)).toReal^2 ≤
        C^2 * ((2*A+2*α^2*∑ i : Fin n,‖partialTestFunctionLpTop (Ω := V) η i‖^2)*
          ‖wkpBaseCoordinateCLM T‖^2+2*B*‖wkpBaseCoordinateCLM T‖) := by
  obtain ⟨C,hC,hSob⟩ := exists_uniform_eLpNorm_le_gradient_on_subdomains
    hWb (Nat.cast_pos.mpr (Fact.out : 0 < n)) hq2 hq
  refine ⟨C,hC,?_⟩
  intro V hV hVW T η hη α A B henergy
  let v := cutoffH1ToH10 hV.isOpen η hη T
  obtain ⟨hv,hSobv⟩ := hSob V hV.isOpen hVW v
  have hs : (eLpNorm (baseRepresentative (v : WkpSpaceOn n 1 2 V)) q (domainMeasure n V)).toReal ≤
      C*‖wkpGradientCLM (v : WkpSpaceOn n 1 2 V)‖ := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hSobv
    rw [ENNReal.toReal_ofReal (mul_nonneg hC.le (norm_nonneg _))] at h
    exact h
  have hcut := native_norm_gradient_cutoff_sq_le η hη T
  have hcut' := mul_le_mul_of_nonneg_left hcut (sq_nonneg α)
  have hs' := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ENNReal.toReal_nonneg hs 2) (sq_nonneg α)
  have hcore : α^2*‖wkpGradientCLM (v : WkpSpaceOn n 1 2 V)‖^2 ≤
      (2*A+2*α^2*∑ i : Fin n,‖partialTestFunctionLpTop (Ω := V) η i‖^2)*
        ‖wkpBaseCoordinateCLM T‖^2+2*B*‖wkpBaseCoordinateCLM T‖ := by
    dsimp only [v] at *
    nlinarith only [hcut',henergy]
  refine ⟨hv,?_⟩
  have hscaled := mul_le_mul_of_nonneg_left hcore (sq_nonneg C)
  nlinarith only [hs',hscaled]


end WeightedCalderon.CriticalRegularity
