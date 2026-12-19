module

public import SupportedHigherCutoffEquation
public import CutoffCommutatorDensity

/-! A genuine higher Sobolev representative fixes its H1 state and zero trace
by actual weak-derivative uniqueness. The supported higher commutator is
then constructed for the FIXED actual cutoffH10 state. No higher forcing
membership, unknown trace, or global equation is a supplied certificate.
Reuse: pinned Apache-2.0 PDEAtlas order restriction/weak products and
Mathlib Lp uniqueness. New wrapper: Codex AI. -/

@[expose] public section
noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Distributions Sobolev ENNReal

namespace SobolevSpace.GraphSpace

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {Ω : Set (ℝ^n)}

theorem higherRepresentative_lower_H1_eq
    (hΩ : IsOpen Ω) {k : ℕ} (hk : 1 ≤ k)
    (U : W^{k,2}(Ω)) (u : H¹₀(Ω))
    (hU : wkpBaseCoordinateCLM U = baseCoordCLM u) :
    lowerOrderCLM (n := n) (k := 1) (m := k) (p := 2) (Ω := Ω) hk U =
      u.val := by
  apply WkpSpaceOn.ext_of_base_ae hΩ
  change baseRepresentative
      (lowerOrderCLM (n := n) (k := 1) (m := k) (p := 2) (Ω := Ω) hk U)
      =ᵐ[domainMeasure n Ω] baseRepresentative u.val
  rw [baseRepresentative_lowerOrderCLM]
  exact Filter.EventuallyEq.of_eq
    (congrArg (fun f : DerivLp n 2 Ω => (f : ℝ^n → ℝ)) hU)

theorem exists_actual_supported_higher_commutator
    (hΩ : IsOpen Ω) (k : ℕ) (hk : 0 < k)
    (A : Fin n → Fin n → W^{k+1,∞}(Ω))
    (F : W^{k,2}(Ω)) (U : W^{k+1,2}(Ω)) (u : H¹₀(Ω))
    (hU : wkpBaseCoordinateCLM U = baseCoordCLM u)
    (ρ : 𝓓((⊤ : Opens (ℝ^n)), ℝ))
    (hu : ∀ v : H¹₀(Ω),
      (∑ i : Fin n, ∑ j : Fin n,
        inner ℝ
          (((A i j : WkpAmbientOn n (k+1) ∞ Ω) (baseIndex n (k+1)) :
            DerivLp n ∞ Ω) • derivCoordCLM j u)
          (derivCoordCLM i (cutoffH10 hΩ ρ v))) =
        inner ℝ
          ((F : WkpAmbientOn n k 2 Ω) (baseIndex n k) : DerivLp n 2 Ω)
          (baseCoordCLM (cutoffH10 hΩ ρ v))) :
    ∃ G : W^{k,2}(Ω),
      (tsupport ρ.toFun).indicator
          (((G : WkpAmbientOn n k 2 Ω) (baseIndex n k) : DerivLp n 2 Ω) :
            ℝ^n → ℝ)
        =ᵐ[domainMeasure n Ω]
          (((G : WkpAmbientOn n k 2 Ω) (baseIndex n k) : DerivLp n 2 Ω) :
            ℝ^n → ℝ) ∧
      IsWeakDivergenceSolution
        (fun i j => ((A i j : WkpAmbientOn n (k+1) ∞ Ω)
          (baseIndex n (k+1)) : DerivLp n ∞ Ω))
        ((G : WkpAmbientOn n k 2 Ω) (baseIndex n k) : DerivLp n 2 Ω)
        (cutoffH10 hΩ ρ u) := by
  have hLower := higherRepresentative_lower_H1_eq hΩ (by omega) U u hU
  have htrace : lowerOrderCLM (n := n) (k := 1) (m := k+1) (p := 2)
      (Ω := Ω) (by omega) U ∈ (h10SubmoduleOn (n := n) (Ω := Ω)).toSubmodule := by
    rw [hLower]
    exact u.property
  let u' : H¹₀(Ω) :=
    ⟨lowerOrderCLM (n := n) (k := 1) (m := k+1) (p := 2)
      (Ω := Ω) (by omega) U,htrace⟩
  have hu' : u' = u := Subtype.ext hLower
  obtain ⟨w,hw,G,hs,hweak⟩ :=
    exists_supported_higher_cutoff_equation k hk hΩ A F U htrace ρ
      (by
        intro v
        change (∑ i : Fin n, ∑ j : Fin n,
          inner ℝ
            (((A i j : WkpAmbientOn n (k+1) ∞ Ω) (baseIndex n (k+1)) :
              DerivLp n ∞ Ω) • derivCoordCLM j u')
            (derivCoordCLM i (cutoffH10 hΩ ρ v))) =
          inner ℝ
            ((F : WkpAmbientOn n k 2 Ω) (baseIndex n k) : DerivLp n 2 Ω)
            (baseCoordCLM (cutoffH10 hΩ ρ v))
        rw [hu']
        exact hu v)
  have hUb : baseRepresentative U = (baseCoordCLM u : ℝ^n → ℝ) :=
    congrArg (fun f : DerivLp n 2 Ω => (f : ℝ^n → ℝ)) hU
  change (baseCoordCLM w : ℝ^n → ℝ) =ᵐ[domainMeasure n Ω]
    (fun x => ρ.toFun x * baseRepresentative U x) at hw
  rw [hUb] at hw
  have hc : (baseCoordCLM (cutoffH10 hΩ ρ u) : ℝ^n → ℝ)
      =ᵐ[domainMeasure n Ω] fun x => ρ.toFun x * baseCoordCLM u x := by
    rw [baseCoordCLM_cutoffH10]
    filter_upwards [Lp.coeFn_lpSMul (r := 2)
      (testFunctionLpTop (n := n) (Ω := Ω) ρ) (baseCoordCLM u),
      testFunctionLpTop_apply_ae (n := n) (Ω := Ω) ρ] with x hx hρ
    rw [hx,Pi.smul_apply',hρ,smul_eq_mul]
  have hwc : w = cutoffH10 hΩ ρ u := by
    apply Subtype.ext
    apply WkpSpaceOn.ext_of_base_ae hΩ
    exact hw.trans hc.symm
  subst w
  exact ⟨G,hs,hweak⟩

end SobolevSpace.GraphSpace
