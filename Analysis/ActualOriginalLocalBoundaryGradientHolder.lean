module
public import ActualLinearBoundaryGradientHolderFromTrace
public import ActualLocalDivergenceRestriction
public import ActualUniformBoundaryTraceField
public import ActualUniformOriginalBoundaryGradientTrace
public import ActualUniformOriginalBoundaryMeanSquare
import Mathlib.Tactic
/-! Original LOCAL Dirichlet PDE constructs a single actual continuous weak-gradient representative and positive-exponent Holder control toward its boundary face. Both trace field and every-radius L2 error/value budgets are DERIVED from that same original PDE and global gradient energy. All smaller-domain tests are genuine zero extensions with proved support. The constants here may depend on the original state energy; they precede all observation sets. Explicit hypotheses are the actual compact SPD boundary-centre data, original local all-H10 equation, and local Holder coefficients/forcing/ellipticity. No trace, pointwise gradient representative, local Holder, convergence, or oscillation certificate is supplied. Mathlib/PDEAtlas and independently reviewed project proofs reused with attribution. Codex AI. -/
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

theorem exists_actual_original_local_boundary_gradient_holder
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
    (P0 : EuclideanSpace ℝ (Fin (m+1))) (hP0 : P0 ∈ HalfSpace.boundary (m+1))
    (hP0K : P0 ∈ Kset) {α Λ : ℝ} (hα : 0 < α) (hΛ : 0 ≤ Λ) :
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
      ∀ (Ω : Set (EuclideanSpace ℝ (Fin (m+1)))) (hΩ : IsOpen Ω)
        (hΩU : Ω ⊆ HalfSpace.upper (m+1)),
      Ω ⊆ ball P0 R →
      (∀ i j,HolderOnWith K γ (A i j) Ω) →
      (∀ y ∈ Ω,∀ i j,‖A i j y‖ ≤ Λ) →
      (∀ y ∈ Ω,∀ ξ : Fin (m+1) → ℝ,
        α*∑ i,ξ i*ξ i ≤ ∑ i,∑ j,A i j y*ξ j*ξ i) →
      (∀ i,HolderOnWith M γ (f i) Ω) →
      ∃ (ρ : ℝ) (η C : ℝ≥0)
        (G : Fin (m+1) → EuclideanSpace ℝ (Fin (m+1)) → ℝ),
        0 < ρ ∧ ρ ≤ 1/4 ∧ 0 < η ∧ η < 1 ∧
        (∀ i,ContinuousOn (G i) Ω) ∧
        (∀ i,G i =ᵐ[domainMeasure (m+1) Ω]
          wkpCoordinateCLM (singleDerivIndex (m+1) i)
            (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))) ∧
        ∀ S : Set (EuclideanSpace ℝ (Fin (m+1))),
        S ⊆ HalfSpace.upper (m+1) →
        nativeFlatBoundaryFoot '' S ⊆ Kset →
        (∀ x ∈ S,x (PDE.Common.lastIndex (n := m+1)) ≤ ρ) →
        (∀ x ∈ S,ball x (x (PDE.Common.lastIndex (n := m+1))/2) ⊆ Ω) →
        (∀ x ∈ S,∀ y ∈ S,dist x y ≤ ρ) →
        ∀ i,HolderOnWith C η (G i) S := by
  classical
  obtain ⟨τ,Ct,Cb,hτ,hτR,hCt,hCb,hTraceField⟩ :=
    exists_actual_uniform_boundary_trace_field
      hq2 hq A Kset hCompact hCont hPos K M γ hγ0 hγ1 hR hA hFace P0 hP0
  intro a hArep U F f hF hf hEq Ω hΩ hΩU hΩB hAHolder hAbound hell hfHolder
  let E := ∑ j : Fin (m+1),
    ‖wkpCoordinateCLM (singleDerivIndex (m+1) j)
      (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))‖^2
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let H := Ct*(E+1)
  let B := Cb*(E+1)
  have hH : 0 ≤ H := mul_nonneg hCt.le (by linarith only [hE])
  have hB : 0 ≤ B := mul_nonneg hCb.le (by linarith only [hE])
  obtain ⟨c,hc⟩ := hTraceField a hArep U F f hF hf hEq
  let aLoc : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ Ω :=
    fun i j => restrictDerivLp hΩU (a i j)
  let FLoc : Fin (m+1) → DerivLp (m+1) 2 Ω :=
    fun i => restrictDerivLp hΩU (F i)
  let ULoc : H1SpaceOn (m+1) Ω := restrictCLM hΩ.measurableSet hΩU
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
  have hARepLoc (i j : Fin (m+1)) :
      (aLoc i j : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        =ᵐ[domainMeasure (m+1) Ω] A i j :=
    (restrictDerivLp_apply_ae hΩU (a i j)).trans
      ((hArep i j).filter_mono (ae_mono (domainMeasure_le hΩU)))
  have hFRepLoc (i : Fin (m+1)) :
      (FLoc i : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        =ᵐ[domainMeasure (m+1) Ω] f i :=
    (restrictDerivLp_apply_ae hΩU (F i)).trans
      ((hF i).filter_mono (ae_mono (domainMeasure_le hΩU)))
  have hlast : PDE.Common.lastIndex (n := m+1)=Fin.last m := by
    apply Fin.ext
    simp [PDE.Common.lastIndex]
  have hNormal : P0 (Fin.last m)=0 := by
    have hh : P0 (PDE.Common.lastIndex (n := m+1))=0 := hP0
    simpa only [hlast] using hh
  let z0 := (splitTangentialNormal P0).1
  have hFlat : joinTangentialNormal (z0,0)=P0 := by
    have hPair : (z0,(0:ℝ))=splitTangentialNormal P0 := by
      apply Prod.ext
      · rfl
      · simp only [splitTangentialNormal_snd,hNormal]
    rw [hPair,join_splitTangentialNormal]
  have hzK : joinTangentialNormal (z0,0) ∈ Kset := by rw [hFlat]; exact hP0K
  have hLocal := hEq z0 hzK
  rw [hFlat] at hLocal
  have hWeak : ∀ V : H10SpaceOn (m+1) Ω,
      interiorVariableCoeffForm (multiplicationCoefficientOperator aLoc) ULoc V =
        ∑ i,⟪FLoc i,derivCoordCLM i V⟫_ℝ :=
    actual_local_divergence_equation_restrict
      (HalfSpace.isOpen_upper (m+1)) hΩ hΩU hΩB a
        (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) F
      (by intro V hV; exact hLocal V hV)
  obtain ⟨G,hG⟩ := exists_actual_continuous_gradient_of_holder_PDE
    hq2 hq hα hΛ hγ0 hγ1 hΩ aLoc A hAHolder hARepLoc hAbound hell
      ULoc FLoc f hfHolder hFRepLoc hWeak
  obtain ⟨ρ,η,C,hρ,hρQuarter,hρτ,hη,hη1,hHolder⟩ :=
    exists_actual_linear_boundary_gradient_holder_from_trace
      hq2 hq hα hΛ (K := K) (M := M) hγ0 hγ1 hH hB hτ
  refine ⟨ρ,η,C,G,hρ,hρQuarter,hη,hη1,(fun i => (hG i).1),?_,?_⟩
  · intro i
    exact (hG i).2.trans
      (restrictCLM_apply_ae hΩ.measurableSet hΩU
        (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) (singleDerivIndex (m+1) i))
  · intro S hS hFoot hHeight hRoom hDiam
    have hDiam' : ∀ x ∈ S,∀ y ∈ S,dist x y ≤ min (1/4) (τ/8) := by
      intro x hx y hy
      exact le_min ((hDiam x hx y hy).trans hρQuarter)
        ((hDiam x hx y hy).trans (by linarith only [hρτ,hτ] : ρ ≤ τ/8))
    obtain ⟨G',hG'Cont,hG'AE,hG'Holder⟩ :=
      hHolder Ω hΩ hΩU aLoc A hAHolder hARepLoc hAbound hell
        (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
        FLoc f hfHolder hFRepLoc hWeak S c hS hHeight hRoom hDiam'
        (by intro P hP i; exact (hc P (hFoot hP) i).2.2)
        (by
          intro P hP r hr hrτ i
          exact ((hc P (hFoot hP) i).2.1 r hr hrτ).trans_eq (by dsimp only [H]; ring))
    have hSΩ : S ⊆ Ω := by
      intro x hx
      have ht : 0 < x (PDE.Common.lastIndex (n := m+1)) := hS hx
      exact hRoom x hx (by simp only [mem_ball,dist_self]; positivity)
    intro i
    have hEqG := Measure.eqOn_open_of_ae_eq (μ := volume)
      ((hG i).2.trans (hG'AE i).symm) hΩ (hG i).1 (hG'Cont i)
    apply actual_holderOnWith_of_norm_distance_bound
    intro x hx y hy
    rw [hEqG (hSΩ hx),hEqG (hSΩ hy)]
    simpa only [dist_eq_norm] using (hG'Holder i).dist_le hx hy

end WeightedCalderon.CriticalRegularity
