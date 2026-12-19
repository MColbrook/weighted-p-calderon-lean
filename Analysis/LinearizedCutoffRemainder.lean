module

public import LinearizedProductFormula

/-! The literal negative-divergence cutoff remainder of the actual DJ
tensor. The product identity and zero germs on plateaus are proved.
Hence its support lies in the actual compact transition region of the
cutoff; no coefficient regularity outside that region is needed for the
zero-germ argument. This is calculus for the subsequent Green parametrix,
not an assumed parametrix identity or diagonal comparison.
New proof: Codex AI. -/

@[expose] public section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace WeightedCalderon.GreenSource
open MeasureTheory Filter Set
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace Topology

variable {n : ℕ}

 def linearizedCutoffRemainder (p : ℝ) (γ : Space n → ℝ) (a : Space n → Space n)
    (χ u : Space n → ℝ) (x : Space n) : ℝ :=
  -u x * (∑ i : Fin n, PDE.partialDeriv i
      (fun z => fluxDerivative p (γ z) (a z) (gradient χ z) i) x) -
    2 * ⟪gradient χ x,fluxDerivative p (γ x) (a x) (gradient u x)⟫_ℝ

 theorem negative_linearizedDivergence_mul
    (Ω : Set (Space n)) (hΩ : IsOpen Ω) (p : ℝ)
    (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ Ω) (ha : ContDiffOn ℝ (⊤ : ℕ∞) a Ω)
    (hne : ∀ x ∈ Ω, a x ≠ 0) (χ u : Space n → ℝ)
    (hχ : ContDiffOn ℝ (⊤ : ℕ∞) χ Ω) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u Ω)
    (x : Space n) (hx : x ∈ Ω) :
    -(∑ i : Fin n, PDE.partialDeriv i
      (fun y => fluxDerivative p (γ y) (a y) (gradient (fun z => χ z * u z) y) i) x) =
      χ x * (-(∑ i : Fin n, PDE.partialDeriv i
        (fun y => fluxDerivative p (γ y) (a y) (gradient u y) i) x)) +
      linearizedCutoffRemainder p γ a χ u x := by
  have h := linearizedDivergence_mul Ω hΩ p γ a hγ ha hne χ u hχ hu x hx
  dsimp only [linearizedCutoffRemainder]
  linarith

 theorem linearizedCutoffRemainder_zero_of_const_germ
    (p : ℝ) (γ : Space n → ℝ) (a : Space n → Space n) (χ u : Space n → ℝ)
    (c : ℝ) (x : Space n) (heq : χ =ᶠ[𝓝 x] fun _ => c) :
    linearizedCutoffRemainder p γ a χ u x = 0 := by
  have hgrad : gradient χ x = 0 := by rw [heq.gradient_eq,gradient_fun_const]
  have hflux (i : Fin n) : (fun y => fluxDerivative p (γ y) (a y) (gradient χ y) i)
      =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [heq.gradient] with y hy
    rw [hy,gradient_fun_const,map_zero]
    rfl
  have hdiv : (∑ i : Fin n, PDE.partialDeriv i
      (fun z => fluxDerivative p (γ z) (a z) (gradient χ z) i) x) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    unfold PDE.partialDeriv
    rw [(hflux i).fderiv_eq]
    simp
  simp only [linearizedCutoffRemainder,hdiv,hgrad,inner_zero_left,mul_zero,zero_mul,sub_zero]

 theorem linearizedCutoffRemainder_zero_off_support
    (p : ℝ) (γ : Space n → ℝ) (a : Space n → Space n) (χ u : Space n → ℝ)
    (x : Space n) (hx : x ∉ tsupport χ) : linearizedCutoffRemainder p γ a χ u x = 0 :=
  linearizedCutoffRemainder_zero_of_const_germ p γ a χ u 0 x
    (notMem_tsupport_iff_eventuallyEq.mp hx)

 theorem linearizedCutoffRemainder_tsupport_subset
    (p : ℝ) (γ : Space n → ℝ) (a : Space n → Space n) (χ u : Space n → ℝ)
    (B : Set (Space n)) (hB : IsOpen B) (hχone : ∀ x ∈ B, χ x = 1) :
    tsupport (linearizedCutoffRemainder p γ a χ u) ⊆ tsupport χ \ B := by
  apply closure_minimal _ ((isClosed_tsupport χ).sdiff hB)
  intro x hx
  constructor
  · by_contra hout
    exact hx (linearizedCutoffRemainder_zero_off_support p γ a χ u x hout)
  · intro hxB
    have heq : χ =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [hB.mem_nhds hxB] with y hy
      exact hχone y hy
    exact hx (linearizedCutoffRemainder_zero_of_const_germ p γ a χ u 1 x heq)

end WeightedCalderon.GreenSource
end
