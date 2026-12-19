module

public import LocalPoleTestSplit
public import SmoothLinearizedTestPairing

/-!
# Propagation of a genuine local DJ pole law to all compact tests

A locally Lebesgue integrable column that is smooth and DJ-homogeneous away
from its pole, and satisfies a genuine point-source law in one actual pole
neighborhood, satisfies that law for every compact smooth test in R.
A constructed plateau splits the test into the pole part and a part with
compact support away from the pole. Actual forcing additivity and the proved
local formal self-adjoint integration-by-parts identity give the conclusion.

No positivity, pole L2 bound, global H1 state, global point-source certificate
or ellipticity band is a premise. The local point law is an explicitly local
premise; actual Green-kernel applications discharge it by annular comparison.
New proof: Codex AI. The attributed compact test calculus and local
Wronskian pairing by Codex AI are reused.
-/

@[expose] public section
noncomputable section

namespace WeightedCalderon.GreenSource

open MeasureTheory Set Filter SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped ENNReal ContDiff Topology Distributions

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {n : ℕ}

theorem local_pole_law_implies_global_smooth_tests
    (R Q : Set (Space n)) (hR : IsOpen R) (hQ : IsOpen Q) (hQR : Q ⊆ R)
    (q : Space n) (hq : q ∈ Q) (p : ℝ)
    (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ R)
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a R)
    (hne : ∀ x ∈ R, a x ≠ 0)
    (g : Space n → ℝ) (hg : LocallyIntegrableOn g R)
    (hgs : ContDiffOn ℝ (⊤ : ℕ∞) g (R \ {q}))
    (hPDE : ∀ x ∈ R \ {q},
      -(∑ i : Fin n, PDE.partialDeriv i
        (fun z => fluxDerivative p (γ z) (a z) (gradient g z) i) x) = 0)
    (hlocal : ∀ φ : SmoothTest (⟨Q,hQ⟩ : TopologicalSpace.Opens (Space n)),
      (∫ x, g x * smoothLinearizedForcing Q hQ p γ a
        (hγ.mono hQR) (ha.mono hQR) (fun x hx => hne x (hQR hx)) φ x) = φ q)
    (φ : SmoothTest (⟨R,hR⟩ : TopologicalSpace.Opens (Space n))) :
    Integrable (fun x => g x * smoothLinearizedForcing R hR p γ a hγ ha hne φ x) ∧
      (∫ x, g x * smoothLinearizedForcing R hR p γ a hγ ha hne φ x) = φ q := by
  have hi := smoothLinearizedForcing_integrable_mul R hR p γ a hγ ha hne g hg φ
  obtain ⟨φ₀,φ₁,hφq,hsplit⟩ := exists_pole_test_decomposition R Q hR hQ hQR q hq φ
  let H : Set (Space n) := R \ {q}
  have hH : IsOpen H := hR.sdiff isClosed_singleton
  let φ₀R : SmoothTest (⟨R,hR⟩ : TopologicalSpace.Opens (Space n)) :=
    ⟨(φ₀ : Space n → ℝ),φ₀.contDiff,φ₀.hasCompactSupport,φ₀.tsupport_subset.trans hQR⟩
  let φ₁R : SmoothTest (⟨R,hR⟩ : TopologicalSpace.Opens (Space n)) :=
    ⟨(φ₁ : Space n → ℝ),φ₁.contDiff,φ₁.hasCompactSupport,φ₁.tsupport_subset.trans sdiff_subset⟩
  have hsum : φ = φ₀R + φ₁R := by
    ext x
    exact congrFun hsplit x
  have hforce₀ (x : Space n) :
      smoothLinearizedForcing R hR p γ a hγ ha hne φ₀R x =
        smoothLinearizedForcing Q hQ p γ a (hγ.mono hQR) (ha.mono hQR)
          (fun x hx => hne x (hQR hx)) φ₀ x := by
    rw [smoothLinearizedForcing_apply,smoothLinearizedForcing_apply]
    rfl
  have hforce₁ (x : Space n) :
      smoothLinearizedForcing R hR p γ a hγ ha hne φ₁R x =
        smoothLinearizedForcing H hH p γ a (hγ.mono sdiff_subset) (ha.mono sdiff_subset)
          (fun x hx => hne x hx.1) φ₁ x := by
    rw [smoothLinearizedForcing_apply,smoothLinearizedForcing_apply]
    rfl
  have hlocal₀ :
      (∫ x, g x * smoothLinearizedForcing R hR p γ a hγ ha hne φ₀R x) = φ₀ q := by
    simpa only [hforce₀] using hlocal φ₀
  have hpair := smooth_local_linearized_test_pairing H hH p γ a
    (hγ.mono sdiff_subset) (ha.mono sdiff_subset) (fun x hx => hne x hx.1)
    g hgs (smoothTestAsSupported H hH φ₁)
  have haway :
      (∫ x, g x * smoothLinearizedForcing R hR p γ a hγ ha hne φ₁R x) = 0 := by
    calc
      _ = ∫ x, g x * smoothLinearizedForcing H hH p γ a
          (hγ.mono sdiff_subset) (ha.mono sdiff_subset) (fun x hx => hne x hx.1) φ₁ x :=
        integral_congr_ae (Eventually.of_forall fun x => congrArg (g x * ·) (hforce₁ x))
      _ = ∫ x, (-(∑ i : Fin n, PDE.partialDeriv i
          (fun z => fluxDerivative p (γ z) (a z) (gradient g z) i) x)) * φ₁ x :=
        hpair.2.2
      _ = 0 := by
        have hz (x : Space n) :
            (-(∑ i : Fin n, PDE.partialDeriv i
              (fun z => fluxDerivative p (γ z) (a z) (gradient g z) i) x)) * φ₁ x = 0 := by
          by_cases hx : x ∈ H
          · rw [hPDE x hx,zero_mul]
          · rw [image_eq_zero_of_notMem_tsupport
              (f := (φ₁ : Space n → ℝ)) (fun ht => hx (φ₁.tsupport_subset ht)),mul_zero]
        simp only [hz,integral_zero]
  have hi₀ := smoothLinearizedForcing_integrable_mul R hR p γ a hγ ha hne g hg φ₀R
  have hi₁ := smoothLinearizedForcing_integrable_mul R hR p γ a hγ ha hne g hg φ₁R
  refine ⟨hi,?_⟩
  calc
    _ = ∫ x, (g x * smoothLinearizedForcing R hR p γ a hγ ha hne φ₀R x +
        g x * smoothLinearizedForcing R hR p γ a hγ ha hne φ₁R x) := by
      rw [hsum,smoothLinearizedForcing_add]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => mul_add _ _ _
    _ = (∫ x, g x * smoothLinearizedForcing R hR p γ a hγ ha hne φ₀R x) +
        (∫ x, g x * smoothLinearizedForcing R hR p γ a hγ ha hne φ₁R x) :=
      integral_add hi₀ hi₁
    _ = φ q := by rw [hlocal₀,haway,add_zero,hφq]

theorem local_pole_law_implies_global_compact_tests
    (R Q : Set (Space n)) (hR : IsOpen R) (hQ : IsOpen Q) (hQR : Q ⊆ R)
    (q : Space n) (hq : q ∈ Q) (p : ℝ)
    (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ R)
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a R)
    (hne : ∀ x ∈ R, a x ≠ 0)
    (g : Space n → ℝ) (hg : LocallyIntegrableOn g R)
    (hgs : ContDiffOn ℝ (⊤ : ℕ∞) g (R \ {q}))
    (hPDE : ∀ x ∈ R \ {q},
      -(∑ i : Fin n, PDE.partialDeriv i
        (fun z => fluxDerivative p (γ z) (a z) (gradient g z) i) x) = 0)
    (hlocal : ∀ φ : SmoothTest (⟨Q,hQ⟩ : TopologicalSpace.Opens (Space n)),
      (∫ x, g x * smoothLinearizedForcing Q hQ p γ a
        (hγ.mono hQR) (ha.mono hQR) (fun x hx => hne x (hQR hx)) φ x) = φ q)
    (φ : TestFunctionOn n R) :
    Integrable (fun x => g x * (-(∑ i : Fin n, PDE.partialDeriv i
      (fun z => fluxDerivative p (γ z) (a z) (gradient φ.1.toFun z) i) x))) ∧
      (∫ x, g x * (-(∑ i : Fin n, PDE.partialDeriv i
        (fun z => fluxDerivative p (γ z) (a z) (gradient φ.1.toFun z) i) x))) = φ.1.toFun q := by
  let ψ : SmoothTest (⟨R,hR⟩ : TopologicalSpace.Opens (Space n)) :=
    ⟨φ.1.toFun,φ.1.contDiff,φ.1.hasCompactSupport,φ.2⟩
  have h := local_pole_law_implies_global_smooth_tests R Q hR hQ hQR q hq p γ a hγ ha hne
    g hg hgs hPDE hlocal ψ
  have hcoe : (ψ : Space n → ℝ) = φ.1.toFun := rfl
  have hforce (x : Space n) :
      smoothLinearizedForcing R hR p γ a hγ ha hne ψ x =
        -(∑ i : Fin n, PDE.partialDeriv i
          (fun z => fluxDerivative p (γ z) (a z) (gradient φ.1.toFun z) i) x) := by
    rw [smoothLinearizedForcing_apply,hcoe]
  have hvalue : ψ q = φ.1.toFun q := congrFun hcoe q
  simpa only [hforce,hvalue] using h

end WeightedCalderon.GreenSource
