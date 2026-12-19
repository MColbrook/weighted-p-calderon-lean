module

public import DistributionalElliptic

/-!
# Actual compact smooth multipliers and their L2 test jets

The cutoff and every derivative are actual C∞ compact functions, represented
as actual L∞ multipliers. Product rules below identify the actual L2 classes
of the product test and its first two derivatives. They will be used to
localize an L2 distributional equation without assuming a derivative of its
unknown. Reused derivative and Lp proofs: PDEAtlas Team and Mathlib,
Apache-2.0, immutable pins recorded in the accompanying manifests.
New assembly author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Sobolev
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Approximation

variable {n : ℕ}

/-- The actual L∞ class of an arbitrary derivative of a compact C∞ cutoff. -/
def testJetTop (χ : GlobalTest n) (word : List (Fin n)) : DerivLp n ∞ univ :=
  toLpOfContCompact (PDE.iteratedPartialDeriv word χ.1.toFun)
    (PDE.contDiff_top_iteratedPartialDeriv χ.1.contDiff word).continuous
    (SobolevSpace.hasCompactSupport_iteratedPartialDeriv χ.1.hasCompactSupport word)

theorem testJetTop_ae (χ : GlobalTest n) (word : List (Fin n)) :
    (testJetTop χ word : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n univ]
      PDE.iteratedPartialDeriv word χ.1.toFun :=
  toLpOfContCompact_coeFn
    (PDE.contDiff_top_iteratedPartialDeriv χ.1.contDiff word).continuous
    (SobolevSpace.hasCompactSupport_iteratedPartialDeriv χ.1.hasCompactSupport word)

/-- The genuine pointwise product of two compact C∞ tests. -/
def productTest (χ φ : GlobalTest n) : GlobalTest n :=
  ⟨TestFunction.mul χ.1 φ.1, subset_univ _⟩

theorem productTest_first_jet (χ φ : GlobalTest n) (i : Fin n) :
    PDE.iteratedPartialDeriv [i] (productTest χ φ).1.toFun =
      fun x ↦ PDE.iteratedPartialDeriv [i] χ.1.toFun x * φ.1.toFun x +
        χ.1.toFun x * PDE.iteratedPartialDeriv [i] φ.1.toFun x := by
  exact PDE.partialDeriv_mul_of_contDiff i
    (χ.1.contDiff.of_le (by simp)) (φ.1.contDiff.of_le (by simp))

theorem productTest_second_jet (χ φ : GlobalTest n) (i j : Fin n) :
    PDE.iteratedPartialDeriv [j, i] (productTest χ φ).1.toFun =
      fun x ↦ χ.1.toFun x * PDE.iteratedPartialDeriv [j, i] φ.1.toFun x +
        PDE.iteratedPartialDeriv [j] χ.1.toFun x * PDE.iteratedPartialDeriv [i] φ.1.toFun x +
        PDE.iteratedPartialDeriv [i] χ.1.toFun x * PDE.iteratedPartialDeriv [j] φ.1.toFun x +
        PDE.iteratedPartialDeriv [j, i] χ.1.toFun x * φ.1.toFun x := by
  have hχ : Differentiable ℝ χ.1.toFun := χ.1.contDiff.differentiable (by simp)
  have hφ : Differentiable ℝ φ.1.toFun := φ.1.contDiff.differentiable (by simp)
  have hχi : Differentiable ℝ (PDE.iteratedPartialDeriv [i] χ.1.toFun) :=
    (PDE.contDiff_top_iteratedPartialDeriv (f := χ.1.toFun) χ.1.contDiff [i]).differentiable (by simp)
  have hφi : Differentiable ℝ (PDE.iteratedPartialDeriv [i] φ.1.toFun) :=
    (PDE.contDiff_top_iteratedPartialDeriv (f := φ.1.toFun) φ.1.contDiff [i]).differentiable (by simp)
  funext x
  change (PDE.partialDeriv j (PDE.iteratedPartialDeriv [i] (productTest χ φ).1.toFun)) x = _
  rw [productTest_first_jet]
  rw [PDE.partialDeriv_add (i := j)
    (f := fun y ↦ PDE.iteratedPartialDeriv [i] χ.1.toFun y * φ.1.toFun y)
    (g := fun y ↦ χ.1.toFun y * PDE.iteratedPartialDeriv [i] φ.1.toFun y)
    ((hχi x).mul (hφ x)) ((hχ x).mul (hφi x)),
    PDE.partialDeriv_mul (i := j) (f := PDE.iteratedPartialDeriv [i] χ.1.toFun)
      (g := φ.1.toFun) (hχi x) (hφ x),
    PDE.partialDeriv_mul (i := j) (f := χ.1.toFun)
      (g := PDE.iteratedPartialDeriv [i] φ.1.toFun) (hχ x) (hφi x)]
  change _ = χ.1.toFun x * (PDE.partialDeriv j (PDE.partialDeriv i φ.1.toFun)) x +
    (PDE.partialDeriv j χ.1.toFun) x * (PDE.partialDeriv i φ.1.toFun) x +
    (PDE.partialDeriv i χ.1.toFun) x * (PDE.partialDeriv j φ.1.toFun) x +
    (PDE.partialDeriv j (PDE.partialDeriv i χ.1.toFun)) x * φ.1.toFun x
  simp only [PDE.iteratedPartialDeriv]
  ring

theorem testJetLp_product_base (χ φ : GlobalTest n) :
    testJetLp (productTest χ φ) [] = testJetTop χ [] • testJetLp φ [] := by
  apply Lp.ext
  filter_upwards [testJetLp_ae (productTest χ φ) [], testJetTop_ae χ [], testJetLp_ae φ [],
    Lp.coeFn_lpSMul (r := (2 : ℝ≥0∞)) (testJetTop χ []) (testJetLp φ [])]
      with x hp hχ hφ hm
  rw [hp, hm]
  change χ.1.toFun x * φ.1.toFun x = testJetTop χ [] x * testJetLp φ [] x
  rw [hχ, hφ]
  rfl

theorem testJetLp_product_first (χ φ : GlobalTest n) (i : Fin n) :
    testJetLp (productTest χ φ) [i] =
      testJetTop χ [] • testJetLp φ [i] + testJetTop χ [i] • testJetLp φ [] := by
  apply Lp.ext
  filter_upwards [testJetLp_ae (productTest χ φ) [i], testJetTop_ae χ [],
    testJetTop_ae χ [i], testJetLp_ae φ [], testJetLp_ae φ [i],
    Lp.coeFn_lpSMul (r := (2 : ℝ≥0∞)) (testJetTop χ []) (testJetLp φ [i]),
    Lp.coeFn_lpSMul (r := (2 : ℝ≥0∞)) (testJetTop χ [i]) (testJetLp φ []),
    Lp.coeFn_add (testJetTop χ [] • testJetLp φ [i]) (testJetTop χ [i] • testJetLp φ [])]
      with x hp hχ hχi hφ hφi hm1 hm2 ha
  simp only [Pi.add_apply, Pi.smul_apply', smul_eq_mul] at ha hm1 hm2
  rw [hp, ha, hm1, hm2, productTest_first_jet]
  simp only [Pi.smul_apply', smul_eq_mul, hχ, hχi, hφ, hφi, PDE.iteratedPartialDeriv]
  ring

theorem testJetLp_product_second (χ φ : GlobalTest n) (i j : Fin n) :
    testJetLp (productTest χ φ) [j, i] =
      testJetTop χ [] • testJetLp φ [j, i] +
        testJetTop χ [j] • testJetLp φ [i] +
        testJetTop χ [i] • testJetLp φ [j] +
        testJetTop χ [j, i] • testJetLp φ [] := by
  apply Lp.ext
  filter_upwards [testJetLp_ae (productTest χ φ) [j, i],
    testJetTop_ae χ [], testJetTop_ae χ [i], testJetTop_ae χ [j], testJetTop_ae χ [j, i],
    testJetLp_ae φ [], testJetLp_ae φ [i], testJetLp_ae φ [j], testJetLp_ae φ [j, i],
    Lp.coeFn_lpSMul (r := (2 : ℝ≥0∞)) (testJetTop χ []) (testJetLp φ [j, i]),
    Lp.coeFn_lpSMul (r := (2 : ℝ≥0∞)) (testJetTop χ [j]) (testJetLp φ [i]),
    Lp.coeFn_lpSMul (r := (2 : ℝ≥0∞)) (testJetTop χ [i]) (testJetLp φ [j]),
    Lp.coeFn_lpSMul (r := (2 : ℝ≥0∞)) (testJetTop χ [j, i]) (testJetLp φ []),
    Lp.coeFn_add (testJetTop χ [] • testJetLp φ [j, i]) (testJetTop χ [j] • testJetLp φ [i]),
    Lp.coeFn_add (testJetTop χ [] • testJetLp φ [j, i] + testJetTop χ [j] • testJetLp φ [i])
      (testJetTop χ [i] • testJetLp φ [j]),
    Lp.coeFn_add (testJetTop χ [] • testJetLp φ [j, i] + testJetTop χ [j] • testJetLp φ [i] +
      testJetTop χ [i] • testJetLp φ [j]) (testJetTop χ [j, i] • testJetLp φ [])]
      with x hp hχ hχi hχj hχji hφ hφi hφj hφji hm0 hm1 hm2 hm3 ha0 ha1 ha2
  simp only [Pi.add_apply, Pi.smul_apply', smul_eq_mul] at ha0 ha1 ha2 hm0 hm1 hm2 hm3
  rw [hp, ha2, ha1, ha0, hm0, hm1, hm2, hm3, productTest_second_jet]
  simp only [Pi.smul_apply', smul_eq_mul, hχ, hχi, hχj, hχji, hφ, hφi, hφj, hφji,
    PDE.iteratedPartialDeriv]

end WeightedCalderon.Friedrichs
