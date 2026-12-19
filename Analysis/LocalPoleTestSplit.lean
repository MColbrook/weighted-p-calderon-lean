module

public import LinearizedSmoothTest
public import EuclideanPoleCutoffs

/-!
# Genuine compact-test splitting at one pole

A compact smooth test on R is split into an actual compact test in a
prescribed pole neighborhood Q and an actual compact test in R minus the
pole. A real smooth plateau is constructed, rather than supplied.
The first test has the original pole value; the second has a true zero germ.
New proof: Codex AI. The attributed Euclidean compact pole cutoffs
and pinned Mathlib support/compactness/calculus are reused.
-/

@[expose] public section
noncomputable section

namespace WeightedCalderon.GreenSource

open Set Filter
open WeightedCalderon.WeakProblem
open scoped ENNReal ContDiff Topology Distributions

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {n : ℕ}

theorem exists_pole_test_decomposition
    (R Q : Set (Space n)) (hR : IsOpen R) (hQ : IsOpen Q) (hQR : Q ⊆ R)
    (q : Space n) (hq : q ∈ Q)
    (φ : SmoothTest (⟨R,hR⟩ : TopologicalSpace.Opens (Space n))) :
    ∃ φ₀ : SmoothTest (⟨Q,hQ⟩ : TopologicalSpace.Opens (Space n)),
      ∃ φ₁ : SmoothTest (⟨R \ {q},hR.sdiff isClosed_singleton⟩ :
          TopologicalSpace.Opens (Space n)),
        φ₀ q = φ q ∧
          (φ : Space n → ℝ) = fun x => φ₀ x + φ₁ x := by
  obtain ⟨β,hβ,hβc,hβQ,_hβrange,hβone,_hβsmall,_hβzero⟩ :=
    exists_euclidean_pole_cutoffs Q hQ q hq
  let χ : Space n → ℝ := β 0
  let B : Set (Space n) := interior {x | χ x = 1}
  have hB : IsOpen B := isOpen_interior
  have hqB : q ∈ B := mem_interior_iff_mem_nhds.mpr (hβone 0)
  have hχone (x : Space n) (hx : x ∈ B) : χ x = 1 := by
    have he : x ∈ {z : Space n | χ z = 1} :=
      interior_subset (show x ∈ interior {z : Space n | χ z = 1} from hx)
    exact he
  let f₀ : Space n → ℝ := fun x => χ x * φ x
  let f₁ : Space n → ℝ := fun x => (1-χ x) * φ x
  have hs₀ : tsupport f₀ ⊆ tsupport χ := tsupport_mul_subset_left
  have hs₁ : tsupport f₁ ⊆ tsupport (φ : Space n → ℝ) := tsupport_mul_subset_right
  have haway : tsupport f₁ ⊆ Bᶜ := by
    apply closure_minimal _ hB.isClosed_compl
    intro x hx hxB
    exact hx (by simp only [f₁,hχone x hxB,sub_self,zero_mul])
  have hsQ : tsupport f₀ ⊆ Q := hs₀.trans (hβQ 0)
  have hsHole : tsupport f₁ ⊆ R \ {q} := by
    intro x hx
    refine ⟨φ.tsupport_subset (hs₁ hx),?_⟩
    intro hxq
    have heq : x = q := mem_singleton_iff.mp hxq
    subst x
    exact haway hx hqB
  let φ₀ : SmoothTest (⟨Q,hQ⟩ : TopologicalSpace.Opens (Space n)) :=
    ⟨f₀,(hβ 0).mul φ.contDiff,
      (hβc 0).of_isClosed_subset (isClosed_tsupport f₀) hs₀,hsQ⟩
  let φ₁ : SmoothTest (⟨R \ {q},hR.sdiff isClosed_singleton⟩ :
      TopologicalSpace.Opens (Space n)) :=
    ⟨f₁,(contDiff_const.sub (hβ 0)).mul φ.contDiff,
      φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport f₁) hs₁,hsHole⟩
  refine ⟨φ₀,φ₁,?_,?_⟩
  · change χ q * φ q = φ q
    rw [hχone q hqB,one_mul]
  · funext x
    change φ x = χ x * φ x + (1-χ x) * φ x
    ring

end WeightedCalderon.GreenSource
