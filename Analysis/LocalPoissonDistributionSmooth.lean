module

public import MatrixPoissonDistributionSmooth
public import SmoothCompactFunctionGerm
public import LocalEllipticDistributionSmooth

/-! GENUINE local elliptic regularity with arbitrary locally smooth forcing
for a native real distribution. The bounded ball, coefficient native classes,
positive bands and compact smooth forcing are CONSTRUCTED. Actual Poisson
subtraction gives one smooth reading and the ORIGINAL classical source equation.
No L2/H1/regularity/inverse/geometry/source extension certificate is supplied.
Codex AI, retaining existing Mathlib/PDEAtlas/CalderonN notices. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace Filter
open scoped ENNReal Sobolev ContDiff Distributions Topology
open SobolevSpace.GraphSpace
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem elliptic_poisson_distribution_smooth_near
    (S : Opens E) (hn : 0 < n)
    (a : Fin n → Fin n → E → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) (S : Set E))
    (hs : ∀ i j x, x ∈ (S : Set E) → a i j x = a j i x)
    (hp : ∀ x ∈ (S : Set E), Matrix.PosDef (fun i j => a i j x))
    (g : E → ℝ) (hg : ContDiffOn ℝ ∞ g (S : Set E))
    (T : 𝓓'(S,ℝ))
    (hT : ∀ ψ : 𝓓(S,ℝ), T (localMatrixTestOperator S a ha hs ψ) =
      ∫ x, g x * ψ x ∂volume.restrict (S : Set E))
    (q : E) (hq : q ∈ (S : Set E)) :
    ∃ (O : Opens E), q ∈ (O : Set E) ∧ O ≤ S ∧
      ∃ f : E → ℝ, ContDiffOn ℝ ∞ f (O : Set E) ∧
        (∀ x ∈ (O : Set E), -CalderonN.Elliptic.Lop a f x = g x) ∧
        T.comp (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(S,ℝ)) =
          Distribution.ofFun O f (volume.restrict (O : Set E)) ⊤ := by
  obtain ⟨R,Ω,hR,hΩeq,hqΩ,hΩb,hΩc,hΩS⟩ :=
    exists_bounded_open_ball_localization S q hq
  obtain ⟨b,hb,hbs,hbg,hbp,α,A,hA,hArep⟩ :=
    exists_local_positive_matrix_native_data S Ω hΩc hΩS a ha hs hp
  obtain ⟨φ,hφg⟩ := exists_global_compact_smooth_function_germ
    (S : Set E) (closure (Ω : Set E)) S.isOpen hΩc hΩS g hg
  have hΩS' : Ω ≤ S := subset_closure.trans hΩS
  let TΩ : 𝓓'(Ω,ℝ) :=
    T.comp (TestFunction.monoCLM ℝ : 𝓓(Ω,ℝ) →L[ℝ] 𝓓(S,ℝ))
  have hTΩ : ∀ ψ : 𝓓(Ω,ℝ), TΩ (matrixTestOperator b hb Ω ψ) =
      ∫ x, φ x * ψ x ∂volume.restrict (Ω : Set E) := by
    intro ψ
    change T (TestFunction.monoCLM ℝ (matrixTestOperator b hb Ω ψ)) = _
    rw [← enlargeNativeTest_eq_monoCLM hΩS',
      ← localMatrixTestOperator_extension S Ω hΩS' a b ha hs hb
        (fun x hx => hbg x (subset_closure hx)) ψ,hT]
    change (∫ x, g x * ψ x ∂volume.restrict (S : Set E)) = _
    have hi : (∫ x, g x * ψ x ∂volume.restrict (S : Set E)) =
        ∫ x, g x * ψ x ∂volume.restrict (Ω : Set E) := by
      simpa only [mul_comm] using
        native_compact_test_pairing_restrict Ω S hΩS' g ψ
    apply hi.trans
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    rw [(hφg x (subset_closure hx)).eq_of_nhds]
  obtain ⟨O,hqO,hOΩ,f,hf,hpf,hrep⟩ :=
    exists_matrix_poisson_distribution_smooth_near
      Ω hn hΩb A hA b hb hbs hArep hbp φ TΩ hTΩ q hqΩ
  refine ⟨O,hqO,hOΩ.trans hΩS',f,hf,?_,?_⟩
  · intro x hx
    have he := matrix_Lop_congr_coefficient_germs b a f x
      (hbg x (subset_closure (hOΩ hx)))
    calc
      _ = -CalderonN.Elliptic.Lop b f x := congrArg Neg.neg he.symm
      _ = φ x := hpf x hx
      _ = g x := (hφg x (subset_closure (hOΩ hx))).eq_of_nhds
  · rw [← native_distribution_restrict_trans S Ω O hOΩ hΩS' T]
    exact hrep

end WeightedCalderon.DistributionRegularity
end
