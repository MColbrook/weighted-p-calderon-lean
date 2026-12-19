module

public import GreenProductTestOperators

/-!
# Genuine sections and diagonal restrictions of compact product tests

Every section is an actual compact smooth test on the original open set.
The diagonal restriction is also an actual compact test, so its Lebesgue
integral is genuine. The product forcing is the literal first-variable
negative DJ divergence for each section, on every ambient point.

Reuse: pinned Mathlib compact images and calculus; the actual first-slice
derivative identity by Codex AI. New assembly: Codex AI.
-/

@[expose] public section
noncomputable section

namespace WeightedCalderon.GreenSource

open MeasureTheory Set
open WeightedCalderon.WeakProblem
open scoped ENNReal ContDiff Distributions

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {n : ℕ}

theorem productTestSlice_support
    (R : Set (Space n)) (hR : IsOpen R)
    (φ : 𝓓(kernelProductDomain R hR,ℝ)) (y : Space n) :
    HasCompactSupport (fun x : Space n => φ (x,y)) ∧
      tsupport (fun x : Space n => φ (x,y)) ⊆ R := by
  let K := Prod.fst '' tsupport (φ : Space n × Space n → ℝ)
  have hK : IsCompact K := φ.hasCompactSupport.image continuous_fst
  have hs : tsupport (fun x : Space n => φ (x,y)) ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    exact ⟨(x,y),subset_tsupport (φ : Space n × Space n → ℝ) hx,rfl⟩
  have hKR : K ⊆ R := by
    rintro x ⟨z,hz,rfl⟩
    exact (φ.tsupport_subset hz).1
  exact ⟨hK.of_isClosed_subset (isClosed_tsupport _) hs,hs.trans hKR⟩

def productTestSlice
    (R : Set (Space n)) (hR : IsOpen R)
    (φ : 𝓓(kernelProductDomain R hR,ℝ)) (y : Space n) :
    SmoothTest (⟨R,hR⟩ : TopologicalSpace.Opens (Space n)) :=
  let h := productTestSlice_support R hR φ y
  ⟨(fun x => φ (x,y)),φ.contDiff.comp (contDiff_id.prodMk contDiff_const),h.1,h.2⟩

def productTestSliceOn
    (R : Set (Space n)) (hR : IsOpen R)
    (φ : 𝓓(kernelProductDomain R hR,ℝ)) (y : Space n) :
    SobolevSpace.GraphSpace.TestFunctionOn n R :=
  let ψ := productTestSlice R hR φ y
  ⟨⟨(ψ : Space n → ℝ),ψ.contDiff,ψ.hasCompactSupport,subset_univ _⟩,
    ψ.tsupport_subset⟩

theorem productTestDiagonal_support
    (R : Set (Space n)) (hR : IsOpen R)
    (φ : 𝓓(kernelProductDomain R hR,ℝ)) :
    HasCompactSupport (fun x : Space n => φ (x,x)) ∧
      tsupport (fun x : Space n => φ (x,x)) ⊆ R := by
  let K := Prod.fst '' tsupport (φ : Space n × Space n → ℝ)
  have hK : IsCompact K := φ.hasCompactSupport.image continuous_fst
  have hs : tsupport (fun x : Space n => φ (x,x)) ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    exact ⟨(x,x),subset_tsupport (φ : Space n × Space n → ℝ) hx,rfl⟩
  have hKR : K ⊆ R := by
    rintro x ⟨z,hz,rfl⟩
    exact (φ.tsupport_subset hz).1
  exact ⟨hK.of_isClosed_subset (isClosed_tsupport _) hs,hs.trans hKR⟩

def productTestDiagonal
    (R : Set (Space n)) (hR : IsOpen R)
    (φ : 𝓓(kernelProductDomain R hR,ℝ)) :
    SmoothTest (⟨R,hR⟩ : TopologicalSpace.Opens (Space n)) :=
  let h := productTestDiagonal_support R hR φ
  ⟨(fun x => φ (x,x)),φ.contDiff.comp (contDiff_id.prodMk contDiff_id),h.1,h.2⟩

theorem productTestDiagonal_integrable
    (R : Set (Space n)) (hR : IsOpen R)
    (φ : 𝓓(kernelProductDomain R hR,ℝ)) :
    Integrable (fun x : Space n => φ (x,x)) :=
  (productTestDiagonal R hR φ).continuous.integrable_of_hasCompactSupport
    (productTestDiagonal R hR φ).hasCompactSupport

theorem firstProductForcing_eq_slice
    (R : Set (Space n)) (hR : IsOpen R) (p : ℝ)
    (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ R)
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a R)
    (hne : ∀ x ∈ R, a x ≠ 0)
    (φ : 𝓓(kernelProductDomain R hR,ℝ)) (x y : Space n) :
    firstProductForcing p γ a φ (x,y) =
      -(∑ i : Fin n, PDE.partialDeriv i
        (fun z => fluxDerivative p (γ z) (a z)
          (gradient (fun w => φ (w,y)) z) i) x) := by
  have hF := (firstProductFlux_smooth_compact R hR p γ a hγ ha hne φ).1
  unfold firstProductForcing
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  let Fi : Space n × Space n → ℝ := fun z => firstProductFlux p γ a φ z i
  have hd : DifferentiableAt ℝ Fi (x,y) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hF).differentiable (by simp) (x,y))
  have hs := (firstSlice_hasFDerivAt Fi x y hd).fderiv
  unfold PDE.partialDeriv
  change fderiv ℝ Fi (x,y) ((EuclideanSpace.single i 1),0) =
    fderiv ℝ (fun z => Fi (z,y)) x (EuclideanSpace.single i 1)
  rw [hs]
  rfl

end WeightedCalderon.GreenSource
