module

public import SupportedH10CutoffEquation
public import PDE.Spaces.Sobolev.Approximation.Density.Global

/-! Compact-test density for the actual boundary-crossing cutoff operator.
The product remains a genuine compact test in the physical domain, even
when its ambient cutoff crosses the boundary. All-H10 cutoff-test
identities follow from actual density and continuous linear equalizers.
PDEAtlas (Apache-2.0) supplies the Sobolev graph, cutoff and density APIs.
New bridge: Codex AI. -/

set_option backward.isDefEq.respectTransparency false

@[expose] public section
noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped Distributions Sobolev Topology

namespace SobolevSpace.GraphSpace

variable {n : ℕ} {Ω : Set (ℝ^n)}

def cutoffDomainTest (ρ : 𝓓((⊤ : Opens (ℝ^n)), ℝ))
    (φ : TestFunctionOn n Ω) : TestFunctionOn n Ω :=
  ⟨TestFunction.mul ρ φ.1,
    (show tsupport (fun x ↦ ρ.toFun x * φ.1.toFun x) ⊆ _ from
      tsupport_mul_subset_right).trans φ.2⟩

theorem cutoffH10_on_test
    (hΩ : IsOpen Ω) (ρ : 𝓓((⊤ : Opens (ℝ^n)), ℝ))
    (φ : TestFunctionOn n Ω) :
    cutoffH10 hΩ ρ (testFunctionToH10 φ) =
      testFunctionToH10 (cutoffDomainTest ρ φ) := by
  apply Subtype.ext
  apply WkpSpaceOn.ext_of_base_ae hΩ
  have hc := cutoffCLM_base_apply_ae (n := n) (p := 2) (Ω := Ω) ρ
    (testFunctionToH1 φ)
  have hf := mkWkpSpaceOnOfContDiff_apply_ae (n := n) (k := 1) (p := (2 : ENNReal))
    (Ω := Ω) φ.1.toFun φ.1.contDiff φ.1.hasCompactSupport (baseIndex n 1)
  have hp := mkWkpSpaceOnOfContDiff_apply_ae (n := n) (k := 1) (p := (2 : ENNReal))
    (Ω := Ω) (cutoffDomainTest ρ φ).1.toFun
    (cutoffDomainTest ρ φ).1.contDiff
    (cutoffDomainTest ρ φ).1.hasCompactSupport (baseIndex n 1)
  filter_upwards [hc,hf,hp] with x hx hφ hprod
  simp only [baseIndex_toList,PDE.iteratedPartialDeriv] at hφ hprod
  have hφ' : wkpBaseCoordinateCLM (testFunctionToH1 φ) x = φ.1.toFun x := by
    simpa only [wkpBaseCoordinateCLM_apply,testFunctionToH1] using hφ
  have hp0 : wkpBaseCoordinateCLM
      (testFunctionToH1 (cutoffDomainTest ρ φ)) x =
      (cutoffDomainTest ρ φ).1.toFun x := by
    simpa only [wkpBaseCoordinateCLM_apply,testFunctionToH1] using hprod
  have hp' : wkpBaseCoordinateCLM
      (testFunctionToH1 (cutoffDomainTest ρ φ)) x = ρ.toFun x * φ.1.toFun x :=
    hp0.trans (TestFunction.mul_apply ρ φ.1 x)
  have hc' : wkpBaseCoordinateCLM
      (cutoffCLM (n := n) (p := 2) (Ω := Ω) ρ (testFunctionToH1 φ)) x =
      ρ.toFun x * wkpBaseCoordinateCLM (testFunctionToH1 φ) x := by
    simpa only [wkpBaseCoordinateCLM_apply] using hx
  change wkpBaseCoordinateCLM
      (cutoffCLM (n := n) (p := 2) (Ω := Ω) ρ (testFunctionToH1 φ)) x =
    wkpBaseCoordinateCLM (testFunctionToH1 (cutoffDomainTest ρ φ)) x
  rw [hc',hφ',hp']

theorem cutoff_test_equation_dense
    (hΩ : IsOpen Ω) (V : Set (ℝ^n))
    (ρ : 𝓓((⊤ : Opens (ℝ^n)), ℝ)) (hρ : tsupport ρ.toFun ⊆ V)
    (L M : H¹₀(Ω) →L[ℝ] ℝ)
    (htest : ∀ φ : TestFunctionOn n Ω, tsupport φ.1.toFun ⊆ V →
      L (testFunctionToH10 φ) = M (testFunctionToH10 φ))
    (v : H¹₀(Ω)) :
    L (cutoffH10 hΩ ρ v) = M (cutoffH10 hΩ ρ v) := by
  let L' := L.comp (cutoffH10 hΩ ρ)
  let M' := M.comp (cutoffH10 hΩ ρ)
  have hc : (L' : H¹₀(Ω) → ℝ) ∘ testFunctionToH10Linear =
      (M' : H¹₀(Ω) → ℝ) ∘ testFunctionToH10Linear := by
    funext φ
    change L (cutoffH10 hΩ ρ (testFunctionToH10 φ)) =
      M (cutoffH10 hΩ ρ (testFunctionToH10 φ))
    rw [cutoffH10_on_test hΩ ρ φ]
    exact htest _ (tsupport_mul_subset_left.trans hρ)
  have heq := (denseRange_testFunctionToH10Linear (n := n) (Ω := Ω)).equalizer
    L'.continuous M'.continuous hc
  exact congrFun heq v

end SobolevSpace.GraphSpace
