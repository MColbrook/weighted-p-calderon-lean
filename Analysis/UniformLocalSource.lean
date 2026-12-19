module

public import LinearizedWeakForm
public import PDE.Analysis.Variational.LaxMilgram

/-! The unshifted Dirichlet source inverse for the actual uniformly
noncritical linearized weighted p-Laplace tensor.  It maps actual L2
sources continuously and linearly into the actual H10 graph space and
satisfies the literal tensor integral equation against every H10 test.
The construction uses the proved bounded-domain Poincare coercivity,
Mathlib Lax-Milgram, and the PDEAtlas solveCLM/load-functional interfaces
(Apache-2.0, pinned source attribution in the project records).  No Green
kernel, inverse positivity, point-source law, or regularity witness is
assumed.  Every positive dimension, including dimension two, is retained.
New bridge: Codex AI. -/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace WeightedCalderon.GreenSource

open MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem PDE.Analysis.Variational
open scoped InnerProductSpace ENNReal Sobolev Topology

variable {n : ℕ} {Ω : Set (Space n)}

/-- The actual Lax-Milgram source operator for an essentially bounded,
uniformly elliptic matrix on a bounded domain.  There is no added mass
term. -/
def matrixDirichletSource (hn : 0 < n) (hΩb : Bornology.IsBounded Ω)
    (A : Fin n → Fin n → DerivLp n ∞ Ω) {α : ℝ}
    (hA : AEUniformlyElliptic A α) : DerivLp n 2 Ω →L[ℝ] H¹₀(Ω) :=
  (solveCLM (V := H¹₀(Ω)) (variableCoeffForm (multiplicationCoefficientOperator A))
    (variableCoeffForm_isCoercive hn hΩb (multiplicationCoefficientOperator A)
      (integratedElliptic_multiplication_of_ae A hA))).comp (loadFunctionalCLM (n := n) (Ω := Ω))

 theorem matrixDirichletSource_weak (hn : 0 < n) (hΩb : Bornology.IsBounded Ω)
    (A : Fin n → Fin n → DerivLp n ∞ Ω) {α : ℝ}
    (hA : AEUniformlyElliptic A α) (F : DerivLp n 2 Ω) (W : H¹₀(Ω)) :
    variableCoeffForm (multiplicationCoefficientOperator A)
      (matrixDirichletSource hn hΩb A hA F) W = loadFunctional F W := by
  let B := variableCoeffForm (multiplicationCoefficientOperator A)
  let hc := variableCoeffForm_isCoercive hn hΩb (multiplicationCoefficientOperator A)
    (integratedElliptic_multiplication_of_ae A hA)
  change B (solveCLM (V := H¹₀(Ω)) B hc (loadFunctional F)) W = loadFunctional F W
  simpa only [solveCLM_apply] using solve.isWeakSolution B hc (loadFunctional F) W

 theorem matrixDirichletSource_unique (hn : 0 < n) (hΩb : Bornology.IsBounded Ω)
    (A : Fin n → Fin n → DerivLp n ∞ Ω) {α : ℝ}
    (hA : AEUniformlyElliptic A α) (F : DerivLp n 2 Ω) (U : H¹₀(Ω))
    (hU : ∀ W : H¹₀(Ω),
      variableCoeffForm (multiplicationCoefficientOperator A) U W = loadFunctional F W) :
    U = matrixDirichletSource hn hΩb A hA F := by
  exact IsWeakSolution.unique (variableCoeffForm (multiplicationCoefficientOperator A))
    (variableCoeffForm_isCoercive hn hΩb (multiplicationCoefficientOperator A)
      (integratedElliptic_multiplication_of_ae A hA)) (loadFunctional F)
    hU (matrixDirichletSource_weak hn hΩb A hA F)

 theorem matrixDirichletSource_value_symmetry (hn : 0 < n)
    (hΩb : Bornology.IsBounded Ω) (A : Fin n → Fin n → DerivLp n ∞ Ω)
    {α : ℝ} (hA : AEUniformlyElliptic A α) (hsym : AESymmetricCoefficient A)
    (F G : DerivLp n 2 Ω) :
    ⟪baseCoordCLM (matrixDirichletSource hn hΩb A hA F), G⟫_ℝ =
      ⟪F, baseCoordCLM (matrixDirichletSource hn hΩb A hA G)⟫_ℝ := by
  let S := matrixDirichletSource hn hΩb A hA
  have hSG := matrixDirichletSource_weak hn hΩb A hA G (S F)
  have hSF := matrixDirichletSource_weak hn hΩb A hA F (S G)
  rw [loadFunctional_apply] at hSG hSF
  calc
    _ = ⟪G, baseCoordCLM (S F)⟫_ℝ := real_inner_comm _ _
    _ = variableCoeffForm (multiplicationCoefficientOperator A) (S G) (S F) := hSG.symm
    _ = variableCoeffForm (multiplicationCoefficientOperator A) (S F) (S G) :=
      variableCoeffForm_symm (symmetricCoefficientOperator_multiplication_of_ae A hsym) _ _
    _ = _ := hSF

section ActualTensor

variable (Ω : Set (Space n)) (hn : 0 < n) (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (p c C δ N : ℝ) (hp : 1 < p)
    (hc : 0 < c) (hC : 0 ≤ C) (hδ : 0 < δ) (hN : 0 < N)
    (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ Ω) (ha : ContDiffOn ℝ (⊤ : ℕ∞) a Ω)
    (hlo : ∀ x ∈ Ω, c ≤ γ x) (hhi : ∀ x ∈ Ω, γ x ≤ C)
    (halo : ∀ x ∈ Ω, δ ≤ ‖a x‖) (hahi : ∀ x ∈ Ω, ‖a x‖ ≤ N)

/-- Genuine bounded linear inverse of the unshifted DJ Dirichlet form.
All coefficient realization and coercivity are constructed from the
actual smooth weight/background and the displayed noncritical bands. -/
def uniformDJSource : DerivLp n 2 Ω →L[ℝ] H¹₀(Ω) :=
  matrixDirichletSource hn hΩb
    (LinearizedLocal.coefficientLp Ω hΩ p c C δ N hc hC hδ hN γ a hγ ha hlo hhi halo hahi)
    (LinearizedLocal.coefficientLp_elliptic Ω hΩ p c C δ N hc hC hδ hN γ a
      hγ ha hlo hhi halo hahi hp)

 theorem uniformDJSource_weak (F : DerivLp n 2 Ω) (W : H¹₀(Ω)) :
    Integrable (fun x => ⟪fluxDerivative p (γ x) (a x)
      (wkpGradientCLM (uniformDJSource Ω hn hΩ hΩb p c C δ N hp hc hC hδ hN γ a
        hγ ha hlo hhi halo hahi F).val x), wkpGradientCLM W.val x⟫_ℝ)
      (SobolevSpace.domainMeasure n Ω) ∧
    (∫ x, ⟪fluxDerivative p (γ x) (a x)
      (wkpGradientCLM (uniformDJSource Ω hn hΩ hΩb p c C δ N hp hc hC hδ hN γ a
        hγ ha hlo hhi halo hahi F).val x), wkpGradientCLM W.val x⟫_ℝ
      ∂SobolevSpace.domainMeasure n Ω) =
      ∫ x, F x * wkpBaseCoordinateCLM W.val x ∂SobolevSpace.domainMeasure n Ω := by
  let A := LinearizedLocal.coefficientLp Ω hΩ p c C δ N hc hC hδ hN γ a
    hγ ha hlo hhi halo hahi
  have hAe := LinearizedLocal.coefficientLp_ae Ω hΩ p c C δ N hc hC hδ hN γ a
    hγ ha hlo hhi halo hahi
  have hEll := LinearizedLocal.coefficientLp_elliptic Ω hΩ p c C δ N hc hC hδ hN γ a
    hγ ha hlo hhi halo hahi hp
  let S := uniformDJSource Ω hn hΩ hΩb p c C δ N hp hc hC hδ hN γ a hγ ha hlo hhi halo hahi
  have hform := LinearizedLocal.interior_form_eq_tensor p γ a A hAe (S F).val W
  refine ⟨hform.1, ?_⟩
  calc
    _ = variableCoeffForm (multiplicationCoefficientOperator A) (S F) W := hform.2.symm
    _ = loadFunctional F W := matrixDirichletSource_weak hn hΩb A hEll F W
    _ = _ := loadFunctional_eq_integral F W

 theorem uniformDJSource_unique (F : DerivLp n 2 Ω) (U : H¹₀(Ω))
    (hU : ∀ W : H¹₀(Ω),
      (∫ x, ⟪fluxDerivative p (γ x) (a x) (wkpGradientCLM U.val x),
        wkpGradientCLM W.val x⟫_ℝ ∂SobolevSpace.domainMeasure n Ω) =
        ∫ x, F x * wkpBaseCoordinateCLM W.val x ∂SobolevSpace.domainMeasure n Ω) :
    U = uniformDJSource Ω hn hΩ hΩb p c C δ N hp hc hC hδ hN γ a
      hγ ha hlo hhi halo hahi F := by
  let A := LinearizedLocal.coefficientLp Ω hΩ p c C δ N hc hC hδ hN γ a
    hγ ha hlo hhi halo hahi
  have hAe := LinearizedLocal.coefficientLp_ae Ω hΩ p c C δ N hc hC hδ hN γ a
    hγ ha hlo hhi halo hahi
  have hEll := LinearizedLocal.coefficientLp_elliptic Ω hΩ p c C δ N hc hC hδ hN γ a
    hγ ha hlo hhi halo hahi hp
  apply matrixDirichletSource_unique hn hΩb A hEll F U
  intro W
  calc
    _ = ∫ x, ⟪fluxDerivative p (γ x) (a x) (wkpGradientCLM U.val x),
        wkpGradientCLM W.val x⟫_ℝ ∂SobolevSpace.domainMeasure n Ω :=
      (LinearizedLocal.interior_form_eq_tensor p γ a A hAe U.val W).2
    _ = _ := hU W
    _ = _ := (loadFunctional_eq_integral F W).symm

 theorem uniformDJSource_value_symmetry (F G : DerivLp n 2 Ω) :
    ⟪wkpBaseCoordinateCLM
      (uniformDJSource Ω hn hΩ hΩb p c C δ N hp hc hC hδ hN γ a
        hγ ha hlo hhi halo hahi F).val, G⟫_ℝ =
      ⟪F, wkpBaseCoordinateCLM
        (uniformDJSource Ω hn hΩ hΩb p c C δ N hp hc hC hδ hN γ a
          hγ ha hlo hhi halo hahi G).val⟫_ℝ := by
  let A := LinearizedLocal.coefficientLp Ω hΩ p c C δ N hc hC hδ hN γ a
    hγ ha hlo hhi halo hahi
  have hAe := LinearizedLocal.coefficientLp_ae Ω hΩ p c C δ N hc hC hδ hN γ a
    hγ ha hlo hhi halo hahi
  have hEll := LinearizedLocal.coefficientLp_elliptic Ω hΩ p c C δ N hc hC hδ hN γ a
    hγ ha hlo hhi halo hahi hp
  have hsym : AESymmetricCoefficient A := by
    intro i j
    filter_upwards [hAe i j, hAe j i] with x hij hji
    rw [hij, hji]
    exact LinearizedLocal.coefficient_symmetric p γ a i j x
  exact matrixDirichletSource_value_symmetry hn hΩb A hEll hsym F G

end ActualTensor

end WeightedCalderon.GreenSource
end
