module

public import GreenAnnularCorrectionSmooth
public import LocalTensorEquation

/-! The cutoff error of a genuinely smooth separated two-variable kernel
is an actual ambient compact smooth source for each pole. Its support is
proved to lie in the same fixed transition carrier. Integrals against this
source therefore reduce to that literal compact carrier. All outside
coefficient/kernel values remain arbitrary. New source construction:
Codex AI. Includes dimension two. -/

@[expose] public section
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace WeightedCalderon.GreenSource
open MeasureTheory Set
open WeightedCalderon.WeakProblem

variable {n : ℕ}
variable (Ω : TopologicalSpace.Opens (Space n)) (U Y : Set (Space n)) (hU : IsOpen U) (hY : IsOpen Y)
    (p : ℝ) (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ U) (ha : ContDiffOn ℝ (⊤ : ℕ∞) a U)
    (hne : ∀ x ∈ U, a x ≠ 0) (χ : SmoothTest Ω)
    (B : Set (Space n)) (hB : IsOpen B) (hχone : ∀ x ∈ B, χ x = 1)
    (htrans : tsupport (χ : Space n → ℝ) \ B ⊆ U) (hUΩ : U ⊆ (Ω : Set (Space n)))
    (L : Space n × Space n → ℝ) (hL : ContDiffOn ℝ (⊤ : ℕ∞) L (U ×ˢ Y))

 def compactAnnularSource (y : Space n) (hy : y ∈ Y) : SmoothTest Ω := by
  have h := cutoffRemainder_source_smooth_compact (Ω : Set (Space n)) U Y hU hY p γ a hγ ha hne χ
    χ.contDiff.contDiffOn χ.hasCompactSupport B hB hχone htrans hUΩ L hL y hy
  exact ⟨linearizedCutoffRemainder p γ a χ (fun z => L (z,y)),h.1,h.2.1,h.2.2⟩

local notation "source" => compactAnnularSource Ω U Y hU hY p γ a hγ ha hne χ B hB hχone htrans hUΩ L hL

 theorem compactAnnularSource_apply (y : Space n) (hy : y ∈ Y) (x : Space n) :
    source y hy x = linearizedCutoffRemainder p γ a χ (fun z => L (z,y)) x := rfl

 theorem compactAnnularSource_tsupport_subset (y : Space n) (hy : y ∈ Y) :
    tsupport (source y hy : Space n → ℝ) ⊆ tsupport (χ : Space n → ℝ) \ B :=
  linearizedCutoffRemainder_tsupport_subset p γ a χ (fun z => L (z,y)) B hB hχone

 theorem compactAnnularSource_integral_eq_transition (y : Space n) (hy : y ∈ Y)
    (f : Space n → ℝ) :
    (∫ x, f x * source y hy x ∂domainMeasure Ω) =
      ∫ x in tsupport (χ : Space n → ℝ) \ B, f x * source y hy x := by
  have hsupport := compactAnnularSource_tsupport_subset Ω U Y hU hY p γ a hγ ha hne χ B hB hχone htrans hUΩ L hL y hy
  exact LinearizedLocal.integral_domain_eq_window (Ω : Set (Space n)) (tsupport (χ : Space n → ℝ) \ B)
    ((χ.hasCompactSupport.diff hB).measurableSet) (htrans.trans hUΩ) (fun x => f x * source y hy x)
    (fun x hx => by rw [image_eq_zero_of_notMem_tsupport (fun hs => hx (hsupport hs)),mul_zero])

end WeightedCalderon.GreenSource
end
