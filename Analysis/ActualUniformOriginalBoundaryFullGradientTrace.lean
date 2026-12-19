module
public import ActualHalfballPowerTraceError
public import ActualUniformOriginalBoundaryFullMeanSquare
import Mathlib.Tactic
/-! Original LOCAL Dirichlet PDE constructs actual boundary gradient trace values
and an L2 approximation at EVERY smaller physical halfball, controlled by the
ORIGINAL global gradient energy. Constants precede all compact boundary centres,
Lp realizations, states and forcing representatives. No boundary value,
Lebesgue-point, transformed PDE, Holder or energy certificate is assumed.
Attributed actual PDE comparison, weak shear/reflection, geometry and Mathlib
geometric Cauchy/Jensen proofs are reused. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric Filter SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace
open scoped ENNReal NNReal Sobolev Topology InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩

theorem exists_actual_uniform_original_boundary_full_gradient_trace
    {q : ℝ≥0∞} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < m+1 then Inequalities.pStar (m+1) 2 else 4 : ℝ≥0))
    (A : Fin (m+1) → Fin (m+1) → EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (Kset : Set (EuclideanSpace ℝ (Fin (m+1)))) (hCompact : IsCompact Kset)
    (hCont : ContinuousOn (fun P => (fun i j => A i j P :
      Matrix (Fin (m+1)) (Fin (m+1)) ℝ)) Kset)
    (hPos : ∀ P ∈ Kset,Matrix.PosDef (fun i j => A i j P))
    (K M γ : ℝ≥0) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (B0 : ℝ) (hB0 : 0 ≤ B0)
    {R : ℝ} (hR : 0 < R)
    (hA : ∀ z : EuclideanSpace ℝ (Fin m),joinTangentialNormal (z,0) ∈ Kset →
      ∀ i j, ∀ y ∈
        {y : EuclideanSpace ℝ (Fin (m+1)) | 0 ≤ y (Fin.last m)} ∩
          ball (joinTangentialNormal (z,0)) R,
        ‖A i j y - A i j (joinTangentialNormal (z,0))‖ ≤
          (K : ℝ) * dist y (joinTangentialNormal (z,0)) ^ (γ : ℝ)) :
    ∃ τ C : ℝ, 0 < τ ∧ τ ≤ R ∧ 0 < C ∧
      ∀ z : EuclideanSpace ℝ (Fin m),joinTangentialNormal (z,0) ∈ Kset →
      ∀ a : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)),
      (∀ i j, (a i j : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] A i j) →
      ∀ (U : H10SpaceOn (m+1) (HalfSpace.upper (m+1)))
        (F : Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
        (f : Fin (m+1) → EuclideanSpace ℝ (Fin (m+1)) → ℝ),
      (∀ i, (F i : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] f i) →
      (∀ i, ∀ y ∈
        {y : EuclideanSpace ℝ (Fin (m+1)) | 0 ≤ y (Fin.last m)} ∩
          ball (joinTangentialNormal (z,0)) R,
        ‖f i y - f i (joinTangentialNormal (z,0))‖ ≤
          (M : ℝ) * dist y (joinTangentialNormal (z,0)) ^ (γ : ℝ)) →
      (∀ V : H10SpaceOn (m+1) (HalfSpace.upper (m+1)),
        (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
          x ∉ ball (joinTangentialNormal (z,0)) R →
            wkpBaseCoordinateCLM
              (V : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) x = 0) →
        variableCoeffForm (multiplicationCoefficientOperator a) U V =
          ∑ i, ⟪F i,derivCoordCLM i V⟫_ℝ) →
      (∀ j : Fin (m+1),∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x∈ball (joinTangentialNormal (z,0)) R →
          ‖wkpCoordinateCLM (singleDerivIndex (m+1) j)
            (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) x‖ ≤ B0) →
      let P := joinTangentialNormal (z,0)
      ∃ c : Fin (m+1) → ℝ,∀ k : Fin (m+1),
        Tendsto (fun j : ℕ => ⨍ x in ball P (τ*(1/2:ℝ)^j),
          wkpCoordinateCLM (singleDerivIndex (m+1) k)
            (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) x
              ∂domainMeasure (m+1) (HalfSpace.upper (m+1))) atTop (𝓝 (c k)) ∧
        ∀ t : ℝ,0 < t → t ≤ τ →
          (⨍ x in ball P t,
            ‖wkpCoordinateCLM (singleDerivIndex (m+1) k)
              (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) x-c k‖^2
                ∂domainMeasure (m+1) (HalfSpace.upper (m+1))) ≤
          C*t^(2*(γ : ℝ)) := by
  obtain ⟨τ,C0,hτ,hτR,hC0,hDecay⟩ :=
    exists_actual_uniform_original_boundary_full_meanSquare_decay
      hq2 hq A Kset hCompact hCont hPos K M γ hγ0 hγ1 B0 hB0 hR hA
  have hγR : 0 < (γ : ℝ) := by exact_mod_cast hγ0
  obtain ⟨Ct,hCt,hTrace⟩ :=
    exists_uniform_actual_halfball_power_trace_error (n := m+1) (γ := 2*(γ : ℝ)) (by positivity)
  refine ⟨τ,Ct*C0,hτ,hτR,mul_pos hCt hC0,?_⟩
  intro z hz a hArep U F f hF hf hU hGradBound
  dsimp only
  let P := joinTangentialNormal (z,0)
  have hP : P ∈ HalfSpace.boundary (m+1) := by
    have hlast : PDE.Common.lastIndex (n := m+1)=Fin.last m := by
      apply Fin.ext
      simp [PDE.Common.lastIndex]
    change P (PDE.Common.lastIndex (n := m+1))=0
    rw [hlast]
    simp [P]
  have hDec := hDecay z hz a hArep U F f hF hf hU hGradBound
  have hOne (k : Fin (m+1)) :
      ∃ ck : ℝ,
        Tendsto (fun j : ℕ => ⨍ x in ball P (τ*(1/2:ℝ)^j),
          wkpCoordinateCLM (singleDerivIndex (m+1) k)
            (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) x
              ∂domainMeasure (m+1) (HalfSpace.upper (m+1))) atTop (𝓝 ck) ∧
        ∀ t : ℝ,0 < t → t ≤ τ →
          (⨍ x in ball P t,
            ‖wkpCoordinateCLM (singleDerivIndex (m+1) k)
              (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) x-ck‖^2
                ∂domainMeasure (m+1) (HalfSpace.upper (m+1))) ≤
          Ct*C0*t^(2*(γ : ℝ)) := by
    apply hTrace (wkpCoordinateCLM (singleDerivIndex (m+1) k)
      (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))) P hP hτ hC0.le
    intro t ht htτ
    exact (hDec t ht htτ k).trans_eq (by ring)
  choose c hc using hOne
  refine ⟨c,?_⟩
  intro k
  refine ⟨(hc k).1,?_⟩
  intro t ht htτ
  exact ((hc k).2 t ht htτ).trans_eq (by ring)

end WeightedCalderon.CriticalRegularity
