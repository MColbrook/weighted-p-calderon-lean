module
public import ActualHalfballTraceEnergy
public import ActualUniformOriginalBoundaryGradientTrace
public import ActualUniformOriginalBoundaryMeanSquare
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

theorem exists_actual_uniform_boundary_trace_field
    {q : ℝ≥0∞} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < m+1 then Inequalities.pStar (m+1) 2 else 4 : ℝ≥0))
    (A : Fin (m+1) → Fin (m+1) → EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (Kset : Set (EuclideanSpace ℝ (Fin (m+1)))) (hCompact : IsCompact Kset)
    (hCont : ContinuousOn (fun P => (fun i j => A i j P :
      Matrix (Fin (m+1)) (Fin (m+1)) ℝ)) Kset)
    (hPos : ∀ P ∈ Kset,Matrix.PosDef (fun i j => A i j P))
    (K M γ : ℝ≥0) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {R : ℝ} (hR : 0 < R)
    (hA : ∀ z : EuclideanSpace ℝ (Fin m),joinTangentialNormal (z,0) ∈ Kset →
      ∀ i j, ∀ y ∈
        {y : EuclideanSpace ℝ (Fin (m+1)) | 0 ≤ y (Fin.last m)} ∩
          ball (joinTangentialNormal (z,0)) R,
        ‖A i j y - A i j (joinTangentialNormal (z,0))‖ ≤
          (K : ℝ) * dist y (joinTangentialNormal (z,0)) ^ (γ : ℝ))
    (hFace : Kset ⊆ HalfSpace.boundary (m+1))
    (P0 : EuclideanSpace ℝ (Fin (m+1))) (hP0 : P0 ∈ HalfSpace.boundary (m+1)) :
    ∃ τ Ct Cb : ℝ,0 < τ ∧ τ ≤ R ∧ 0 < Ct ∧ 0 < Cb ∧
      ∀ a : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)),
      (∀ i j,(a i j : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] A i j) →
      ∀ (U : H10SpaceOn (m+1) (HalfSpace.upper (m+1)))
        (F : Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
        (f : Fin (m+1) → EuclideanSpace ℝ (Fin (m+1)) → ℝ),
      (∀ i,(F i : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] f i) →
      (∀ z : EuclideanSpace ℝ (Fin m),joinTangentialNormal (z,0) ∈ Kset →
        ∀ i,∀ y ∈ {y : EuclideanSpace ℝ (Fin (m+1)) | 0 ≤ y (Fin.last m)} ∩
          ball (joinTangentialNormal (z,0)) R,
        ‖f i y-f i (joinTangentialNormal (z,0))‖ ≤
          (M : ℝ)*dist y (joinTangentialNormal (z,0))^(γ : ℝ)) →
      (∀ z : EuclideanSpace ℝ (Fin m),joinTangentialNormal (z,0) ∈ Kset →
        ∀ V : H10SpaceOn (m+1) (HalfSpace.upper (m+1)),
        (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
          x ∉ ball (joinTangentialNormal (z,0)) R →
            wkpBaseCoordinateCLM (V : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) x=0) →
        variableCoeffForm (multiplicationCoefficientOperator a) U V =
          ∑ i,⟪F i,derivCoordCLM i V⟫_ℝ) →
      let E := ∑ j : Fin (m+1),
        ‖wkpCoordinateCLM (singleDerivIndex (m+1) j)
          (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))‖^2
      ∃ c : Fin (m+1) → EuclideanSpace ℝ (Fin (m+1)) → ℝ,
        ∀ P ∈ Kset,∀ i : Fin (m+1),
          Tendsto (fun j : ℕ => ⨍ y in ball P (τ*(1/2:ℝ)^j),
            wkpCoordinateCLM (singleDerivIndex (m+1) i)
              (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) y
              ∂domainMeasure (m+1) (HalfSpace.upper (m+1))) atTop (𝓝 (c i P)) ∧
          (∀ r : ℝ,0 < r → r ≤ τ →
            (⨍ y in ball P r,‖wkpCoordinateCLM (singleDerivIndex (m+1) i)
              (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) y-c i P‖^2
              ∂domainMeasure (m+1) (HalfSpace.upper (m+1))) ≤ Ct*r^(γ : ℝ)*(E+1)) ∧
          ‖c i P‖^2 ≤ Cb*(E+1) := by
  classical
  obtain ⟨τ,Ct,hτ,hτR,hCt,hTrace⟩ :=
    exists_actual_uniform_original_boundary_gradient_trace
      hq2 hq A Kset hCompact hCont hPos K M γ hγ0 hγ1 hR hA
  let μ := domainMeasure (m+1) (HalfSpace.upper (m+1))
  let V0 : ℝ := (μ.real (ball P0 τ))⁻¹
  have hV0 : 0 ≤ V0 := inv_nonneg.mpr measureReal_nonneg
  let Cb : ℝ := 2*Ct*τ^(γ : ℝ)+2*V0
  have hCb : 0 < Cb := by
    dsimp only [Cb]
    exact add_pos_of_pos_of_nonneg
      (mul_pos (mul_pos (by norm_num) hCt) (Real.rpow_pos_of_pos hτ _))
      (mul_nonneg (by norm_num) hV0)
  refine ⟨τ,Ct,Cb,hτ,hτR,hCt,hCb,?_⟩
  intro a hArep U F f hF hf hEq
  dsimp only
  let E := ∑ j : Fin (m+1),
    ‖wkpCoordinateCLM (singleDerivIndex (m+1) j)
      (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))‖^2
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hEach (P : EuclideanSpace ℝ (Fin (m+1))) (hPK : P ∈ Kset) :
      ∃ cp : Fin (m+1) → ℝ,∀ i : Fin (m+1),
        Tendsto (fun j : ℕ => ⨍ y in ball P (τ*(1/2:ℝ)^j),
          wkpCoordinateCLM (singleDerivIndex (m+1) i)
            (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) y ∂μ)
          atTop (𝓝 (cp i)) ∧
        (∀ r : ℝ,0 < r → r ≤ τ →
          (⨍ y in ball P r,‖wkpCoordinateCLM (singleDerivIndex (m+1) i)
            (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) y-cp i‖^2 ∂μ) ≤
              Ct*r^(γ : ℝ)*(E+1)) ∧
        ‖cp i‖^2 ≤ Cb*(E+1) := by
    have hP := hFace hPK
    have hlast : PDE.Common.lastIndex (n := m+1)=Fin.last m := by
      apply Fin.ext
      simp [PDE.Common.lastIndex]
    have hPnormal : P (Fin.last m)=0 := by
      have h0 : P (PDE.Common.lastIndex (n := m+1))=0 := hP
      simpa only [hlast] using h0
    let z := (splitTangentialNormal P).1
    have hFlat : joinTangentialNormal (z,0)=P := by
      have hPair : (z,(0:ℝ))=splitTangentialNormal P := by
        apply Prod.ext
        · rfl
        · simp only [splitTangentialNormal_snd,hPnormal]
      rw [hPair,join_splitTangentialNormal]
    have hzK : joinTangentialNormal (z,0) ∈ Kset := by rw [hFlat]; exact hPK
    obtain ⟨cp,hcp⟩ := hTrace z hzK a hArep U F f hF (hf z hzK) (hEq z hzK)
    rw [hFlat] at hcp
    refine ⟨cp,?_⟩
    intro i
    refine ⟨(hcp i).1,(hcp i).2,?_⟩
    have hErr : (⨍ y in ball P τ,‖wkpCoordinateCLM (singleDerivIndex (m+1) i)
        (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) y-cp i‖^2 ∂μ) ≤
        (Ct*(E+1))*τ^(γ : ℝ) :=
      ((hcp i).2 τ hτ le_rfl).trans_eq (by ring)
    have hn := actual_halfball_trace_norm_sq_le_energy
      (wkpCoordinateCLM (singleDerivIndex (m+1) i)
        (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))) P hP hτ hErr
    have hVolume : μ.real (ball P τ)=μ.real (ball P0 τ) :=
      native_boundary_halfball_real_volume_center P P0 hP hP0 τ
    rw [hVolume] at hn
    have hEi : ‖wkpCoordinateCLM (singleDerivIndex (m+1) i)
        (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))‖^2 ≤ E :=
      Finset.single_le_sum (f := fun j : Fin (m+1) =>
        ‖wkpCoordinateCLM (singleDerivIndex (m+1) j)
          (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))‖^2)
        (fun j (_ : j ∈ Finset.univ) => sq_nonneg _) (Finset.mem_univ i)
    have hEi1 : ‖wkpCoordinateCLM (singleDerivIndex (m+1) i)
        (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))‖^2 ≤ E+1 := by
      linarith only [hEi]
    calc
      _ ≤ 2*((Ct*(E+1))*τ^(γ : ℝ))+2*V0*
          ‖wkpCoordinateCLM (singleDerivIndex (m+1) i)
            (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))‖^2 := hn
      _ ≤ 2*((Ct*(E+1))*τ^(γ : ℝ))+2*V0*(E+1) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hEi1 (by positivity))
      _ = _ := by dsimp only [Cb]; ring
  let c : Fin (m+1) → EuclideanSpace ℝ (Fin (m+1)) → ℝ :=
    fun i P => if hPK : P ∈ Kset then Classical.choose (hEach P hPK) i else 0
  refine ⟨c,?_⟩
  intro P hPK i
  simpa only [c,dif_pos hPK] using Classical.choose_spec (hEach P hPK) i

end WeightedCalderon.CriticalRegularity
