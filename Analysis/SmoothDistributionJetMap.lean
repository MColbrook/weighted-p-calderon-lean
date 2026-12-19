module

public import LocalClassicalWordAlgebra
public import NativeDistributionReadingUniqueness
public import SupportedCLMOrderBound

/-! Functional-algebra support: actual smooth native distribution readings determine one linear classical jet, and a PROVED finite-stage bound makes it a CLM. These explicit generic hypotheses must be derived by the elliptic application; this is not an assumed PDE regularity bridge. Codex AI; native reading uniqueness, local derivative calculus and Mathlib supported seminorm topology reused. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace Filter
open scoped ContDiff Distributions Topology
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem exists_supported_smooth_reading_jet_CLM_of_proved_bounds
    (Ω O : Opens E) (L : Compacts E) (b : List (Fin n)) (x : E) (hx : x ∈ (O : Set E))
    (P : 𝓓_{L}(E,ℝ) →ₗ[ℝ] 𝓓'(Ω,ℝ))
    (hsmooth : ∀ f : 𝓓_{L}(E,ℝ), ∃ v : E → ℝ, ContDiffOn ℝ ∞ v (O : Set E) ∧
      (P f).comp (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(Ω,ℝ)) =
        Distribution.ofFun O v (volume.restrict (O : Set E)) ⊤)
    (r : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ (f : 𝓓_{L}(E,ℝ)) (v : E → ℝ), ContDiffOn ℝ ∞ v (O : Set E) →
      (P f).comp (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(Ω,ℝ)) =
        Distribution.ofFun O v (volume.restrict (O : Set E)) ⊤ →
      ‖PDE.iteratedPartialDeriv b v x‖ ≤
        C*(((Finset.Iic r).sup (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ L)) f)) :
    ∃ J : 𝓓_{L}(E,ℝ) →L[ℝ] ℝ,
      ∀ (f : 𝓓_{L}(E,ℝ)) (v : E → ℝ), ContDiffOn ℝ ∞ v (O : Set E) →
        (P f).comp (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(Ω,ℝ)) =
          Distribution.ofFun O v (volume.restrict (O : Set E)) ⊤ →
        J f = PDE.iteratedPartialDeriv b v x := by
  choose v hv hrep using hsmooth
  let j (f : 𝓓_{L}(E,ℝ)) := PDE.iteratedPartialDeriv b (v f) x

  have hident (f : 𝓓_{L}(E,ℝ)) (w : E → ℝ)
      (hw : ContDiffOn ℝ ∞ w (O : Set E))
      (hread : (P f).comp (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(Ω,ℝ)) =
        Distribution.ofFun O w (volume.restrict (O : Set E)) ⊤) :
      j f = PDE.iteratedPartialDeriv b w x := by
    have he := native_smooth_function_distribution_injective O (v f) w (hv f) hw
      ((hrep f).symm.trans hread)
    have heq : v f =ᶠ[nhds x] w := by
      filter_upwards [O.isOpen.mem_nhds hx] with y hy
      exact he hy
    exact (heq.iteratedPartialDeriv b).eq_of_nhds
  have hli (f : 𝓓_{L}(E,ℝ)) : LocallyIntegrableOn (v f) (O : Set E)
      (volume.restrict (O : Set E)) :=
    (hv f).continuousOn.locallyIntegrableOn O.isOpen.measurableSet
  have hact (f : 𝓓_{L}(E,ℝ)) (ψ : 𝓓(O,ℝ)) :
      P f (TestFunction.monoCLM ℝ ψ) =
        Distribution.ofFun O (v f) (volume.restrict (O : Set E)) ⊤ ψ :=
    congrArg (fun T : 𝓓'(O,ℝ) => T ψ) (hrep f)
  have hadd (f g : 𝓓_{L}(E,ℝ)) : j (f+g) = j f+j g := by
    have hr : (P (f+g)).comp
        (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(Ω,ℝ)) =
        Distribution.ofFun O (v f+v g) (volume.restrict (O : Set E)) ⊤ := by
      rw [Distribution.ofFun_add (hli f) (hli g)]
      ext ψ
      change P (f+g) (TestFunction.monoCLM ℝ ψ) = _
      rw [map_add,ContinuousLinearMap.add_apply,hact,hact]
      rfl
    rw [hident (f+g) (v f+v g) ((hv f).add (hv g)) hr]
    exact iteratedPartialDeriv_add_on_of_contDiffOn O b (v f) (v g) (hv f) (hv g) x hx
  have hsmul (c : ℝ) (f : 𝓓_{L}(E,ℝ)) : j (c • f) = c • j f := by
    have hr : (P (c • f)).comp
        (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(Ω,ℝ)) =
        Distribution.ofFun O (c • v f) (volume.restrict (O : Set E)) ⊤ := by
      rw [Distribution.ofFun_smul]
      ext ψ
      change P (c • f) (TestFunction.monoCLM ℝ ψ) = _
      rw [map_smul,ContinuousLinearMap.smul_apply,hact]
      rfl
    rw [hident (c • f) (c • v f) ((hv f).const_smul c) hr]
    exact congrFun (PDE.iteratedPartialDeriv_const_smul c b (v f)) x
  let J : 𝓓_{L}(E,ℝ) →L[ℝ] ℝ :=
    ContDiffMapSupportedIn.mkCLMtoNormedSpace (𝕜 := ℝ) j hadd hsmul
      ⟨Finset.Iic r,C,hC,fun f => hbound f (v f) (hv f) (hrep f)⟩
  exact ⟨J,fun f w hw hr => hident f w hw hr⟩

end WeightedCalderon.DistributionRegularity
end
