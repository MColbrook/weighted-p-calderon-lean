module

public import PDE.Elliptic.Regularity.Interior.H2Compactness
public import PDE.Spaces.Sobolev.GraphSpace.Operators.OrderRestriction
public import PDE.Spaces.Sobolev.Boundary.ZeroTrace.ExtensionByZero

/-!
# Uniform coefficient budgets for the actual quantitative H2 theorem

The bound is explicit in common coefficient, Lipschitz and cutoff budgets,
not an existential constant chosen separately for each operator. The actual
H2 representative and its weak-derivative norm bounds are constructed by
the pinned PDEAtlas difference-quotient/weak-compactness theorem. This file
retains its actual H1-zero-trace weak-equation input; source localization,
scaling and lower-order forcing identities must be proved separately.
No semiclassical estimate is assumed or asserted from fixed-operator existence.

New budget proof: Codex AI. Analytic H2 proof:
PDEAtlas Team, Apache-2.0, immutable pin
5667695a5658fd715b2b0066e961f33fe056b258, rechecked in Lean4.35.0.
-/

@[expose] public section

set_option maxHeartbeats 1500000

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set
open TopologicalSpace
open scoped ENNReal Sobolev Distributions
open SobolevSpace SobolevSpace.GraphSpace

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

/-- A common numerical budget: K bounds coefficient L∞ norms, L bounds
Lipschitz constants, Q bounds the cutoff, P bounds its derivatives.
F is the forcing norm and M is the H1 state bound. -/
def uniformH2Budget (n : ℕ) (K L Q P F alpha gamma M : ℝ) : ℝ :=
  (∑ _j : Fin n, (∑ _i : Fin n, 2 * K * P * M) ^ 2 / alpha) +
    (∑ _i : Fin n, (∑ _j : Fin n, L * (Q * M)) ^ 2 / alpha) +
    (∑ _i : Fin n, ∑ _j : Fin n, 2 * L * (Q * M) * P * M) +
    F ^ 2 / gamma + (gamma / 4) *
      ((Q * (Q * M)) ^ 2 + ∑ _i : Fin n, 2 * (2 * Q * P * M) ^ 2)

/-- The same energy polynomial with nonnegative numerical entries only. -/
def numericH2Budget (n : ℕ) (A C : Fin n → Fin n → NNReal)
    (P d : Fin n → NNReal) (q : NNReal) (F alpha gamma M : ℝ) : ℝ :=
  (∑ j, (∑ i, 2 * (A i j : ℝ) * (P i : ℝ) * M) ^ 2 / alpha) +
    (∑ i, (∑ j, (C i j : ℝ) * (d j : ℝ)) ^ 2 / alpha) +
    (∑ i, ∑ j, 2 * (C i j : ℝ) * (d j : ℝ) * (P i : ℝ) * M) +
    F ^ 2 / gamma + (gamma / 4) *
      (((q : ℝ) * ((q : ℝ) * M)) ^ 2 +
        ∑ i, 2 * (2 * (q : ℝ) * (P i : ℝ) * M) ^ 2)

theorem numericH2Budget_le_uniform
    (A C : Fin n → Fin n → NNReal) (P d : Fin n → NNReal) (q : NNReal)
    (F alpha gamma M K L Q Pmax : ℝ) (halpha : 0 < alpha) (hgamma : 0 < gamma)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hL : 0 ≤ L) (hQ : 0 ≤ Q) (hP : 0 ≤ Pmax)
    (hAK : ∀ i j, (A i j : ℝ) ≤ K) (hCL : ∀ i j, (C i j : ℝ) ≤ L)
    (hqQ : (q : ℝ) ≤ Q) (hPP : ∀ i, (P i : ℝ) ≤ Pmax) (hdM : ∀ i, (d i : ℝ) ≤ Q * M) :
    numericH2Budget n A C P d q F alpha gamma M ≤ uniformH2Budget n K L Q Pmax F alpha gamma M := by
  unfold numericH2Budget uniformH2Budget
  gcongr <;> first | exact hAK _ _ | exact hCL _ _ | exact hqQ | exact hPP _ | exact hdM _ | positivity

theorem localizedDifferenceBound_le_uniformH2Budget
    (A : Fin n → Fin n → DerivLp n ∞ univ) (C : Fin n → Fin n → NNReal)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ))
    (d0u : Fin n → DerivLp n 2 univ) (F alpha gamma M K L Q P : ℝ)
    (halpha : 0 < alpha) (hgamma : 0 < gamma) (hM : 0 ≤ M)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hQ : 0 ≤ Q) (hP : 0 ≤ P)
    (hAK : ∀ i j, ‖A i j‖ ≤ K) (hCL : ∀ i j, (C i j : ℝ) ≤ L)
    (hηQ : ‖testFunctionLpTop (n := n) (Ω := univ) η‖ ≤ Q)
    (hdηP : ∀ i, ‖partialTestFunctionLpTop (n := n) (Ω := univ) η i‖ ≤ P)
    (hd0u : ∀ i, ‖d0u i‖ ≤ M) :
    localizedDifferenceBound A C η d0u F alpha gamma M ≤ uniformH2Budget n K L Q P F alpha gamma M := by
  have hw (i : Fin n) : ‖testFunctionLpTop (n := n) (Ω := univ) η • d0u i‖ ≤ Q * M :=
    (Lp.norm_smul_le _ _).trans (mul_le_mul hηQ (hd0u i) (norm_nonneg _) hQ)
  exact numericH2Budget_le_uniform (fun i j ↦ ‖A i j‖₊) C
    (fun i ↦ ‖partialTestFunctionLpTop (n := n) (Ω := univ) η i‖₊)
    (fun i ↦ ‖testFunctionLpTop (n := n) (Ω := univ) η • d0u i‖₊)
    ‖testFunctionLpTop (n := n) (Ω := univ) η‖₊ F alpha gamma M K L Q P
      halpha hgamma hM hK hL hQ hP hAK hCL hηQ hdηP hw

/-- The parameter uses the common cutoff budget, so it is the same for
every coefficient tuple satisfying the displayed bounds. -/
def uniformH2Absorption (alpha Q : ℝ) : ℝ := alpha / (2 * (Q ^ 2 + 1))

theorem uniformH2Absorption_properties {alpha Q q : ℝ}
    (halpha : 0 < alpha) (hq : 0 ≤ q) (hQ : 0 ≤ Q) (hqQ : q ≤ Q) :
    0 < uniformH2Absorption alpha Q ∧
      uniformH2Absorption alpha Q * q ^ 2 < alpha ∧
      alpha / 4 ≤ (alpha - uniformH2Absorption alpha Q * q ^ 2) / 2 := by
  let gamma := uniformH2Absorption alpha Q
  have hg : 0 < gamma := by dsimp [gamma, uniformH2Absorption]; positivity
  have heq : gamma * (Q ^ 2 + 1) = alpha / 2 := by
    dsimp [gamma, uniformH2Absorption]
    have hden : Q ^ 2 + 1 ≠ 0 := by positivity
    field_simp
  have hsq : q ^ 2 ≤ Q ^ 2 := by nlinarith
  have hb : gamma * q ^ 2 ≤ alpha / 2 := by
    have h := mul_le_mul_of_nonneg_left hsq hg.le
    nlinarith
  exact ⟨hg, by dsimp [gamma] at hb; linarith, by dsimp [gamma] at hb; linarith⟩

/-- The actual H2 estimate now has a common right side for every actual
operator satisfying the same coefficient/Lipschitz/cutoff budgets. -/
theorem exists_zeroTrace_local_h2_with_uniform_budgets
    (hΩopen : IsOpen Ω) (A : Fin n → Fin n → DerivLp n ∞ univ)
    (a : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (C : Fin n → Fin n → NNReal) (ha : ∀ i j, LipschitzWith (C i j) (a i j))
    (hrep : ∀ i j, (A i j : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] a i j)
    {alpha : ℝ} (halpha : 0 < alpha) (hA : AEUniformlyElliptic A alpha)
    (f : DerivLp n 2 Ω) (u : H¹₀(Ω))
    (hu : PDE.Analysis.Variational.IsWeakSolution
      (variableCoeffForm (n := n) (Ω := Ω)
        (multiplicationCoefficientOperator (n := n) (Ω := Ω)
          (fun i j ↦ restrictDerivLp (n := n) (p := ∞) (subset_univ Ω) (A i j))))
      (loadFunctional (n := n) (Ω := Ω) f) u)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) (hηΩ : tsupport η.toFun ⊆ Ω)
    (V : Set (EuclideanSpace ℝ (Fin n))) (hV : MeasurableSet V) (hηone : ∀ x ∈ V, η.toFun x = 1)
    (K L Q P : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L) (hQ : 0 ≤ Q) (hP : 0 ≤ P)
    (hAK : ∀ i j, ‖A i j‖ ≤ K) (hCL : ∀ i j, (C i j : ℝ) ≤ L)
    (hηQ : ‖testFunctionLpTop (n := n) (Ω := univ) η‖ ≤ Q)
    (hdηP : ∀ i, ‖partialTestFunctionLpTop (n := n) (Ω := univ) η i‖ ≤ P) :
    ∃ W : WkpSpaceOn n 2 2 V,
      baseRepresentative W =ᵐ[domainMeasure n V]
        baseRepresentative (ZeroTrace.zeroExtendH10 hΩopen.measurableSet u) ∧
      (∀ i, ((W : WkpAmbientOn n 2 2 V) (firstDerivIndex n 2 (by norm_num) i) :
        EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
          (zeroExtendedGradient hΩopen.measurableSet u i : EuclideanSpace ℝ (Fin n) → ℝ)) ∧
      ∀ a : DerivIndex n 2, ∀ i k : Fin n, a.toList = [i, k] →
        ‖(W : WkpAmbientOn n 2 2 V) a‖ ≤
          Real.sqrt (uniformH2Budget n K L Q P ‖f‖ alpha (uniformH2Absorption alpha Q) ‖u‖ / (alpha / 4)) := by
  let gamma := uniformH2Absorption alpha Q
  have hg := uniformH2Absorption_properties halpha
    (norm_nonneg (testFunctionLpTop (n := n) (Ω := univ) η)) hQ hηQ
  have hgamma : 0 < gamma := hg.1
  have hwpos : 0 < localizedDifferenceWeight η alpha gamma := by
    dsimp only [localizedDifferenceWeight]
    dsimp only [gamma] at *
    linarith [hg.2.1]
  have hwlower : alpha / 4 ≤ localizedDifferenceWeight η alpha gamma := hg.2.2
  obtain ⟨W, hb, hd, hn⟩ := exists_zeroTrace_local_h2_with_bounds_of_absorption hΩopen A a C ha hrep
    halpha hA f u hu η hηΩ V hV hηone hg.1 hg.2.1
  have hgrad (i : Fin n) : ‖zeroExtendedGradient hΩopen.measurableSet u i‖ ≤ ‖u‖ := by
    have h := wkpCoordinateCLM_norm_le (singleDerivIndex n i) (ZeroTrace.zeroExtendH10 hΩopen.measurableSet u)
    rw [ZeroTrace.norm_zeroExtendH10] at h
    simpa only [zeroExtendedGradient, wkpCoordinateCLM_apply] using h
  have hB := localizedDifferenceBound_le_uniformH2Budget A C η
    (zeroExtendedGradient hΩopen.measurableSet u) ‖f‖ alpha gamma ‖u‖ K L Q P
      halpha hg.1 (norm_nonneg _) hK hL hQ hP hAK hCL hηQ hdηP hgrad
  have hB0 : 0 ≤ localizedDifferenceBound A C η (zeroExtendedGradient hΩopen.measurableSet u)
      ‖f‖ alpha gamma ‖u‖ := by
    unfold localizedDifferenceBound
    positivity
  have hdiv : localizedDifferenceBound A C η (zeroExtendedGradient hΩopen.measurableSet u)
      ‖f‖ alpha gamma ‖u‖ / localizedDifferenceWeight η alpha gamma ≤
        uniformH2Budget n K L Q P ‖f‖ alpha gamma ‖u‖ / (alpha / 4) := by
    apply (div_le_div_iff₀ hwpos (show 0 < alpha / 4 by positivity)).mpr
    exact (mul_le_mul_of_nonneg_right hB (by positivity)).trans
      (mul_le_mul_of_nonneg_left hwlower (hB0.trans hB))
  refine ⟨W, hb, hd, ?_⟩
  intro a i k hak
  exact (hn a i k hak).trans (Real.sqrt_le_sqrt hdiv)

end WeightedCalderon.Friedrichs
