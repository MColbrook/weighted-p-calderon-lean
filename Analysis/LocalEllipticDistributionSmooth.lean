module

public import MatrixHarmonicDistributionLocal
public import LocalPositiveMatrixNative
public import LocalSmoothMatrixTests
public import OpenBallLocalization

/-! GENUINE LOCAL ELLIPTIC HYPOELLIPTICITY for real native distributions.
From only local smooth symmetric SPD coefficients and the actual homogeneous
negative-divergence test equation, construct around every point ONE smooth
classical function reading the restricted SAME distribution. The proof derives
bounded ball geometry, smooth coefficient germs, compact uniform ellipticity,
actual native coefficient classes, all-test value/derivative estimates, true
H1 weak reconstruction and actual elliptic smoothness. No L2/H1/regularity,
inverse, Green, ellipticity-band or nested-geometry certificate is an input.
All positive dimensions, including dimension two, are retained.
AI-author Codex AI; root's proved outer ball/H1 reconstruction,
Mathlib, attributed TauCeti and PDEAtlas foundations are reused. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace Filter
open scoped ENNReal Sobolev ContDiff Distributions Topology
open SobolevSpace.GraphSpace
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem native_distribution_restrict_trans
    (S Ω O : Opens E) (hOΩ : O ≤ Ω) (hΩS : Ω ≤ S) (T : 𝓓'(S,ℝ)) :
    (T.comp (TestFunction.monoCLM ℝ : 𝓓(Ω,ℝ) →L[ℝ] 𝓓(S,ℝ))).comp
      (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(Ω,ℝ)) =
      T.comp (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(S,ℝ)) := by
  ext φ
  change T (TestFunction.monoCLM ℝ (TestFunction.monoCLM ℝ φ : 𝓓(Ω,ℝ))) =
    T (TestFunction.monoCLM ℝ φ : 𝓓(S,ℝ))
  congr 1
  rw [← enlargeNativeTest_eq_monoCLM hΩS,
    ← enlargeNativeTest_eq_monoCLM hOΩ,
    ← enlargeNativeTest_eq_monoCLM (hOΩ.trans hΩS)]
  ext x
  rfl

theorem elliptic_harmonic_distribution_smooth_near
    (S : Opens E) (hn : 0 < n)
    (a : Fin n → Fin n → E → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) (S : Set E))
    (hs : ∀ i j x, x ∈ (S : Set E) → a i j x = a j i x)
    (hp : ∀ x ∈ (S : Set E), Matrix.PosDef (fun i j => a i j x))
    (T : 𝓓'(S,ℝ))
    (hT : ∀ ψ : 𝓓(S,ℝ), T (localMatrixTestOperator S a ha hs ψ) = 0)
    (q : E) (hq : q ∈ (S : Set E)) :
    ∃ (O : Opens E), q ∈ (O : Set E) ∧ O ≤ S ∧
      ∃ f : E → ℝ, ContDiffOn ℝ ∞ f (O : Set E) ∧
        (∀ x ∈ (O : Set E), CalderonN.Elliptic.Lop a f x = 0) ∧
        T.comp (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(S,ℝ)) =
          Distribution.ofFun O f (volume.restrict (O : Set E)) ⊤ := by
  obtain ⟨R,Ω,hR,hΩeq,hqΩ,hΩb,hΩc,hΩS⟩ :=
    exists_bounded_open_ball_localization S q hq
  obtain ⟨b,hb,hbs,hbg,hbp,α,A,hA,hArep⟩ :=
    exists_local_positive_matrix_native_data S Ω hΩc hΩS a ha hs hp
  have hΩS' : Ω ≤ S := subset_closure.trans hΩS
  let TΩ : 𝓓'(Ω,ℝ) :=
    T.comp (TestFunction.monoCLM ℝ : 𝓓(Ω,ℝ) →L[ℝ] 𝓓(S,ℝ))
  have hTΩ : ∀ ψ : 𝓓(Ω,ℝ), TΩ (matrixTestOperator b hb Ω ψ) = 0 := by
    intro ψ
    change T (TestFunction.monoCLM ℝ (matrixTestOperator b hb Ω ψ)) = 0
    rw [← enlargeNativeTest_eq_monoCLM hΩS',
      ← localMatrixTestOperator_extension S Ω hΩS' a b ha hs hb
        (fun x hx => hbg x (subset_closure hx)) ψ]
    exact hT (enlargeNativeTest hΩS' ψ)
  obtain ⟨O,hqO,hOΩ,f,hf,hpf,hrep⟩ :=
    exists_matrix_harmonic_distribution_smooth_near
      Ω hn hΩb A hA b hb hbs hArep hbp TΩ hTΩ q hqΩ
  refine ⟨O,hqO,hOΩ.trans hΩS',f,hf,?_,?_⟩
  · intro x hx
    have he := matrix_Lop_congr_coefficient_germs b a f x
      (hbg x (subset_closure (hOΩ hx)))
    exact he.symm.trans (hpf x hx)
  · rw [← native_distribution_restrict_trans S Ω O hOΩ hΩS' T]
    exact hrep

end WeightedCalderon.DistributionRegularity
end
