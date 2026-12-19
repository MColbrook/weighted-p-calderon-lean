module
public import PDE.Analysis.Calculus.ImplicitFunction.Superlevel
public import PDE.Analysis.Calculus.LocalExtension
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
/-! A prescribed positive transverse direction gives a genuine Lipschitz graph
in the SAME prescribed linear coordinates. A true C1 implicit graph is compactly
extended, and its genuine derivative bound gives a global Lipschitz height.
Codex AI; PDEAtlas Team implicit-side/local extension
proofs and Mathlib compact C1 Lipschitz bounds reused (Apache-2.0). -/
@[expose] public noncomputable section
namespace WeightedCalderon.ObservationGeometry
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000

def HasAmbientLipschitzGraphBoundary
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (V : Set E) : Prop :=
  ∀ x ∈ frontier V,
    ∃ (A : E ≃L[ℝ] ((Fin n → ℝ) × ℝ)) (K : NNReal)
      (g : (Fin n → ℝ) → ℝ), LipschitzWith K g ∧
      (A x).2 = g (A x).1 ∧
        ∀ᶠ y in 𝓝 x, y ∈ V ↔ g (A y).1 < (A y).2

theorem exists_lipschitz_graph_of_positive_transverse_derivative
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (hf : ContDiff ℝ 1 f)
    (A : E ≃L[ℝ] ((Fin n → ℝ) × ℝ)) (x : E)
    (hpartial : 0 < fderiv ℝ (fun z => f (A.symm z)) (A x) (0, 1)) :
    ∃ (K : NNReal) (g : (Fin n → ℝ) → ℝ), LipschitzWith K g ∧
      (A x).2 = g (A x).1 ∧
      ∀ᶠ y in 𝓝 x, f x < f y ↔ g (A y).1 < (A y).2 := by
  let F : ((Fin n → ℝ) × ℝ) → ℝ := fun z => f (A.symm z)
  have hF : ContDiff ℝ 1 F := hf.comp A.symm.contDiff
  obtain ⟨g, S, hS, hxS, hg, hgx, hlocal⟩ :=
    hF.contDiffOn.exists_implicit_superlevel_graph isOpen_univ
      (show (1 : ℕ∞) ≤ 1 from le_rfl) (mem_univ (A x)) hpartial
  have hg1 : ContDiffAt ℝ 1 g (A x).1 := hg.contDiffAt (hS.mem_nhds hxS)
  obtain ⟨G, hG, hGc, heq⟩ := hg1.exists_contDiff_compactSupport_eventuallyEq
  obtain ⟨K, hKG⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hGc hG (by simp)
  have hside : ∀ᶠ y in 𝓝 x, f x < f y ↔ g (A y).1 < (A y).2 := by
    have h := A.continuous.continuousAt.eventually hlocal
    simpa only [F, A.symm_apply_apply] using h
  have hheight := heq.comp_tendsto A.continuous.continuousAt.fst
  refine ⟨K, G, hKG, hgx.symm.trans heq.eq_of_nhds, ?_⟩
  filter_upwards [hside, hheight] with y hy hyeq
  change g (A y).1 = G (A y).1 at hyeq
  rwa [hyeq] at hy

end WeightedCalderon.ObservationGeometry
