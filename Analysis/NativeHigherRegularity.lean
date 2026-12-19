module

public import NativeSobolevDensity
public import PDE.Elliptic.Regularity.Interior.DivergenceForm.HigherOrder
public import PDE.Spaces.Sobolev.Localization.Cutoff.HigherOrderExtension

/-!
# Actual whole-space cutoff graph for a weak solution with Sobolev forcing

The higher graph is derived from the genuine native weak equation and
smooth elliptic coefficients. A fixed compact cutoff is then extended
by zero through the proved Sobolev cutoff construction. This lemma is
qualitative: it asserts no h-uniform bound on a coefficient-dependent
regularity constant. The separate scaled estimates supply uniformity.
Author: Codex AI; PDEAtlas/Mathlib reuse Apache-2.0.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set
open scoped ENNReal Sobolev
open SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.CompactSupportLocalization.HigherOrderLocalizedCutoff

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

set_option backward.isDefEq.respectTransparency false

theorem exists_whole_cutoff_higherOrder_of_fullWeak
    (m : ℕ) (hΩ : IsOpen Ω)
    (A : Fin n → Fin n → DerivLp n ∞ Ω)
    (B : Fin n → DerivLp n ∞ Ω) (C : DerivLp n ∞ Ω)
    (a : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (b : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (c : EuclideanSpace ℝ (Fin n) → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ (m + 1) (a i j) Ω)
    (hb : ∀ i, ContDiffOn ℝ (m + 1) (b i) Ω) (hc : ContDiffOn ℝ (m + 1) c Ω)
    (hArep : ∀ i j, (A i j : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω] a i j)
    (hBrep : ∀ i, (B i : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω] b i)
    (hCrep : (C : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω] c)
    {alpha : ℝ} (hEll : AEUniformlyElliptic A alpha)
    (F : WkpSpaceOn n m 2 Ω) (u : H¹(Ω))
    (hu : IsInteriorWeakFullDivergenceSolution A B C (wkpBaseCoordinateCLM F) u)
    (ψ : NativeTest n) (hψ : tsupport ψ.toFun ⊆ Ω) :
    ∃ U : WkpSpaceOn n (m + 2) 2 univ,
      baseRepresentative U =ᵐ[domainMeasure n univ]
        (fun x ↦ ψ.toFun x * baseRepresentative u x) := by
  obtain ⟨V, hV, hKV, hVΩ, hVc⟩ :=
    exists_open_between_and_isCompact_closure ψ.hasCompactSupport hΩ hψ
  obtain ⟨W, hW⟩ := exists_interior_higherOrder_of_contDiffOn m hΩ A B C a b c
    ha hb hc hArep hBrep hCrep hEll F u hu hV hVc hVΩ
  let U := extendByCutoff (n := n) (k := m + 2) (p := (2 : ENNReal)) hV (subset_univ V) ψ hKV W
  have hU := extendByCutoff_base_ae (n := n) (k := m + 2) (p := (2 : ENNReal)) hV (subset_univ V) ψ hKV W
  have hWAE : baseRepresentative W =ᵐ[domainMeasure n V] baseRepresentative u := by
    filter_upwards [restrictDerivLp_apply_ae (subset_closure.trans hVΩ) (wkpBaseCoordinateCLM u)] with x hx
    change wkpBaseCoordinateCLM W x = wkpBaseCoordinateCLM u x
    rw [hW]
    exact hx
  have hWglobal : ∀ᵐ x ∂volume, x ∈ V → baseRepresentative W x = baseRepresentative u x :=
    (ae_restrict_iff' hV.measurableSet).mp hWAE
  refine ⟨U, ?_⟩
  simp only [domainMeasure, Measure.restrict_univ] at hU ⊢
  filter_upwards [hU, hWglobal] with x hx hy
  rw [hx]
  by_cases hxV : x ∈ V
  · rw [hy hxV]
  · have hzero : ψ.toFun x = 0 := image_eq_zero_of_notMem_tsupport (fun ht ↦ hxV (hKV ht))
    rw [hzero, zero_mul, zero_mul]

end WeightedCalderon.Friedrichs
