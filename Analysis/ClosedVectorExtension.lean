module

public import WeakProblem
public import FluxContinuity
public import Mathlib.Topology.TietzeExtension

/-! Actual continuous ambient extensions of closed-domain vector data and
of the original nonlinear flux, INCLUDING critical points. Tietze extension
is proved in pinned Mathlib; a genuine PiLp homeomorphism transfers its
coordinate-space instance. The weight's original smooth-near-closure
hypothesis supplies continuity on the real closure. Continuity of the
original weak-gradient representative remains explicit, not assumed as a
new boundary regularity theorem. No flux trace or Gauss--Green identity is
supplied or claimed here. Author: Codex AI.
Reuse: Mathlib Tietze/PiLp (original Apache-2.0 notices retained) and the
project's attributed all-p true-flux continuity proof. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace WeightedCalderon.WeakProblem

open Set
open scoped ContDiff

set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

 theorem exists_continuous_euclidean_extension
    {n : ℕ} {X : Type*} [TopologicalSpace X] [NormalSpace X]
    (S : Set X) (hS : IsClosed S) (f : X → Space n) (hf : ContinuousOn f S) :
    ∃ F : X → Space n, Continuous F ∧ EqOn F f S := by
  letI : TietzeExtension (Space n) :=
    TietzeExtension.of_homeo (PiLp.homeomorph 2 (fun _ : Fin n ↦ ℝ))
  let cf : C(S,Space n) := ⟨fun x ↦ f x,(continuousOn_iff_continuous_restrict.mp hf)⟩
  obtain ⟨F,hF⟩ := cf.exists_restrict_eq hS
  refine ⟨F,F.continuous,?_⟩
  intro x hx
  exact congrArg (fun h : C(S,Space n) ↦ h ⟨x,hx⟩) hF

 theorem continuousOn_original_flux
    {n : ℕ} {S : Set (Space n)} (p : ℝ) (hp : 1 < p)
    (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContinuousOn γ S) (ha : ContinuousOn a S) :
    ContinuousOn (fun x ↦ flux p (γ x) (a x)) S := by
  rw [continuousOn_iff_continuous_restrict]
  exact Profile.continuous_weighted_flux p hp
    (fun x : S ↦ γ x) (fun x : S ↦ a x)
    (continuousOn_iff_continuous_restrict.mp hγ)
    (continuousOn_iff_continuous_restrict.mp ha)

 theorem exists_continuous_original_flux_extension
    {n : ℕ} (D : SmoothBoundedDomain n) (p : ℝ) (hp : 1 < p)
    (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space n)))) :
    ∃ F : Space n → Space n, Continuous F ∧
      EqOn F (fun x ↦ flux p (γ x) (a x)) (closure (D.carrier : Set (Space n))) := by
  obtain ⟨U,hclU,hγU⟩ := hγ.1
  have hγc : ContinuousOn γ (closure (D.carrier : Set (Space n))) :=
    hγU.continuousOn.mono hclU
  exact exists_continuous_euclidean_extension _ isClosed_closure _
    (continuousOn_original_flux p hp γ a hγc ha)

end WeightedCalderon.WeakProblem
