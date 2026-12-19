module

public import NativeSingleTestEnergy

/-! Native cutoff coordinates for a genuinely admissible H10 element.
Unlike the interior cutoff constructor, these formulas require no support
inside the domain: the actual equality of its H1 value with the product
is enough. Reuse: PDEAtlas Team, Apache-2.0, immutable commit
5667695a5658fd715b2b0066e961f33fe056b258,
Localization/CutoffEquation/ZeroBoundaryCutoff.lean, the proofs of
baseCoordCLM_cutoffH1ToH10 and derivCoordCLM_cutoffH1ToH10.
Generalized interface: Codex AI. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev Distributions

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

 theorem native_admissible_cutoff_base {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (ρ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ))
    (T : WkpSpaceOn n 1 2 Ω) (v : H¹₀(Ω))
    (hv : (v : WkpSpaceOn n 1 2 Ω)=cutoffCLM ρ T) :
    baseCoordCLM v=testFunctionLpTop (Ω := Ω) ρ • wkpBaseCoordinateCLM T := by
  change wkpBaseCoordinateCLM v.val = _
  rw [hv]
  apply Lp.ext
  have hleft := cutoffCLM_base_apply_ae (n := n) (p := 2) (Ω := Ω) ρ T
  have hρ := testFunctionLpTop_apply_ae (n := n) (Ω := Ω) ρ
  have hright := Lp.coeFn_lpSMul (r := (2 : ENNReal))
    (testFunctionLpTop (n := n) (Ω := Ω) ρ) (wkpBaseCoordinateCLM T)
  filter_upwards [hleft,hρ,hright] with x hl hρx hr
  change ((((cutoffCLM (n := n) (p := 2) (Ω := Ω) ρ T : WkpSpaceOn n 1 2 Ω) :
    WkpAmbientOn n 1 2 Ω) (baseIndex n 1) : DerivLp n 2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ) x = _
  rw [hl,hr]
  simp only [smul_eq_mul,Pi.mul_apply]
  rw [hρx]
  rfl

 theorem native_admissible_cutoff_derivative {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (ρ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ))
    (T : WkpSpaceOn n 1 2 Ω) (v : H¹₀(Ω))
    (hv : (v : WkpSpaceOn n 1 2 Ω)=cutoffCLM ρ T) (i : Fin n) :
    derivCoordCLM i v=testFunctionLpTop (Ω := Ω) ρ • wkpCoordinateCLM (singleDerivIndex n i) T +
      partialTestFunctionLpTop (Ω := Ω) ρ i • wkpBaseCoordinateCLM T := by
  change wkpCoordinateCLM (singleDerivIndex n i) v.val = _
  rw [hv]
  apply Lp.ext
  have hleft := cutoffCLM_singleDeriv_apply_ae (n := n) (p := 2) (Ω := Ω) ρ T i
  have hρ := testFunctionLpTop_apply_ae (n := n) (Ω := Ω) ρ
  have hdρ := partialTestFunctionLpTop_apply_ae (n := n) (Ω := Ω) ρ i
  have hmulρ := Lp.coeFn_lpSMul (r := (2 : ENNReal))
    (testFunctionLpTop (n := n) (Ω := Ω) ρ) (wkpCoordinateCLM (singleDerivIndex n i) T)
  have hmuldρ := Lp.coeFn_lpSMul (r := (2 : ENNReal))
    (partialTestFunctionLpTop (n := n) (Ω := Ω) ρ i) (wkpBaseCoordinateCLM T)
  have hadd := Lp.coeFn_add
    (testFunctionLpTop (n := n) (Ω := Ω) ρ • wkpCoordinateCLM (singleDerivIndex n i) T)
    (partialTestFunctionLpTop (n := n) (Ω := Ω) ρ i • wkpBaseCoordinateCLM T)
  filter_upwards [hleft,hρ,hdρ,hmulρ,hmuldρ,hadd] with x hl hρx hdρx hmρ hmdρ ha
  change ((((cutoffCLM (n := n) (p := 2) (Ω := Ω) ρ T : WkpSpaceOn n 1 2 Ω) :
    WkpAmbientOn n 1 2 Ω) (singleDerivIndex n i) : DerivLp n 2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ) x = _
  rw [hl,ha]
  simp only [Pi.add_apply]
  rw [hmρ,hmdρ]
  simp only [smul_eq_mul,Pi.mul_apply]
  rw [hρx,hdρx]
  rfl

end WeightedCalderon.CriticalRegularity
