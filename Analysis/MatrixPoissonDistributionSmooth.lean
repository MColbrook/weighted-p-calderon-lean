module

public import SmoothPoissonResidual
public import NativeDistributionRestriction
public import MatrixHarmonicDistributionLocal
public import MatrixLopLocalAdd
public import MatrixSourceClassical

/-! A true native distribution with compact smooth forcing has a CONSTRUCTED
smooth reading near every point. Subtract the actual Dirichlet solve, prove
the residual harmonic, smooth that SAME residual, then add the independently
constructed smooth source reading. No regularity/source inverse certificate.
Codex AI, with prior native inverse/H1/distribution regularity,
PDEAtlas representative gluing and Mathlib ofFun calculus and their notices. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev ContDiff Distributions
open SobolevSpace.GraphSpace
open WeightedCalderon.GreenSource
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem exists_matrix_poisson_distribution_smooth_near
    (Ω : Opens E) (hn : 0 < n) (hΩb : Bornology.IsBounded (Ω : Set E))
    (A : Fin n → Fin n → DerivLp n ∞ (Ω : Set E)) {α : ℝ}
    (hA : AEUniformlyElliptic A α)
    (a : Fin n → Fin n → E → ℝ) (ha : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hs : ∀ i j x, a i j x = a j i x)
    (hArep : ∀ i j, (A i j : E → ℝ)
      =ᵐ[SobolevSpace.domainMeasure n (Ω : Set E)] a i j)
    (hp : ∀ x ∈ (Ω : Set E), Matrix.PosDef (fun i j => a i j x))
    (φ : 𝓓((⊤ : Opens E),ℝ)) (T : 𝓓'(Ω,ℝ))
    (hT : ∀ ψ : 𝓓(Ω,ℝ), T (matrixTestOperator a ha Ω ψ) =
      ∫ x, φ x * ψ x ∂volume.restrict (Ω : Set E))
    (q : E) (hq : q ∈ (Ω : Set E)) :
    ∃ (O : Opens E), q ∈ (O : Set E) ∧ O ≤ Ω ∧
      ∃ f : E → ℝ, ContDiffOn ℝ ∞ f (O : Set E) ∧
        (∀ x ∈ (O : Set E), -CalderonN.Elliptic.Lop a f x = φ x) ∧
        T.comp (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(Ω,ℝ)) =
          Distribution.ofFun O f (volume.restrict (O : Set E)) ⊤ := by
  let F := nativeCompactTestSource (Ω : Set E) φ
  let u := (matrixDirichletSource hn hΩb A hA F).val
  let Du : 𝓓'(Ω,ℝ) := Distribution.ofFun Ω
    (wkpBaseCoordinateCLM u : E → ℝ) (volume.restrict (Ω : Set E)) ⊤
  obtain ⟨v,hv,hvrep⟩ := matrixSource_exists_smooth_test_global
    Ω hn hΩb A hA a (fun i j => (ha i j).contDiffOn) hArep φ
  have hDu : Du = Distribution.ofFun Ω v (volume.restrict (Ω : Set E)) ⊤ := by
    exact Distribution.ofFun_congr_ae (ae_restrict_of_ae hvrep.symm)
  have hu : IsInteriorWeakDivergenceSolution A F u :=
    matrixDirichletSource_interiorWeak Ω hn hΩb A hA F
  have hvc : ∀ x ∈ (Ω : Set E), -CalderonN.Elliptic.Lop a v x = φ x := by
    exact matrix_weak_representative_classical_source (Ω : Set E) Ω.isOpen A a
      (fun i j => (ha i j).contDiffOn) hArep F u hu v (φ : E → ℝ)
      hv hvrep φ.contDiff.continuous.continuousOn
      (nativeCompactTestSource_ae (Ω : Set E) φ)
  have hR : ∀ ψ : 𝓓(Ω,ℝ), (T-Du) (matrixTestOperator a ha Ω ψ) = 0 :=
    matrixSourceResidual_harmonic Ω hn hΩb A hA a ha hs hArep φ T hT
  obtain ⟨O,hqO,hOΩ,r,hr,hpr,hrep⟩ :=
    exists_matrix_harmonic_distribution_smooth_near
      Ω hn hΩb A hA a ha hs hArep hp (T-Du) hR q hq
  have hvl : LocallyIntegrableOn v (Ω : Set E) (volume.restrict (Ω : Set E)) :=
    hv.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet
  have hvlO : LocallyIntegrableOn v (O : Set E) (volume.restrict (O : Set E)) :=
    (hvl.mono_set hOΩ).mono_measure (Measure.restrict_mono_set volume hOΩ)
  have hrl : LocallyIntegrableOn r (O : Set E) (volume.restrict (O : Set E)) :=
    hr.continuousOn.locallyIntegrableOn O.isOpen.measurableSet
  have hvrest := native_ofFun_restrict O Ω hOΩ v hvl
  refine ⟨O,hqO,hOΩ,r+v,hr.add (hv.mono hOΩ),?_,?_⟩
  · intro x hx
    rw [matrix_Lop_add_on (O : Set E) O.isOpen a ha r v hr (hv.mono hOΩ) x hx,
      hpr x hx,zero_add]
    exact hvc x (hOΩ hx)
  ·
    rw [Distribution.ofFun_add hrl hvlO]
    ext ψ
    have hx := congrArg (fun Q : 𝓓'(O,ℝ) => Q ψ) hrep
    have hvx := congrArg (fun Q : 𝓓'(O,ℝ) => Q ψ) hvrest
    change T (TestFunction.monoCLM ℝ ψ) - Du (TestFunction.monoCLM ℝ ψ) =
      Distribution.ofFun O r (volume.restrict (O : Set E)) ⊤ ψ at hx
    rw [hDu] at hx
    change T (TestFunction.monoCLM ℝ ψ) = _
    change (Distribution.ofFun Ω v (volume.restrict (Ω : Set E)) ⊤)
        (TestFunction.monoCLM ℝ ψ) =
      Distribution.ofFun O v (volume.restrict (O : Set E)) ⊤ ψ at hvx
    change T (TestFunction.monoCLM ℝ ψ) =
      Distribution.ofFun O r (volume.restrict (O : Set E)) ⊤ ψ +
        Distribution.ofFun O v (volume.restrict (O : Set E)) ⊤ ψ
    linarith only [hx,hvx]
  
end WeightedCalderon.DistributionRegularity
end
