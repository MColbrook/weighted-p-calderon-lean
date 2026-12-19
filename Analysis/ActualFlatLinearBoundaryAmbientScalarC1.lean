module
public import ActualFlatLinearBoundaryGradient
public import ActualAmbientScalarClosedJet
public import NativeScalarFromClosedGradient
public import ActualCoordinateScalarJet
public import ActualFlatBoundaryPatchGeometry
public import HolderClosureExtension
import Mathlib.Tactic

/-! Original LOCAL flat linear Dirichlet PDE constructs an ACTUAL scalar representative with interior C1 regularity, zero face values, SAME native base and gradient rows, and a true Holder relative Frechet jet on the closed halfspace. Scalar continuity comes from actual odd H10 reflection and native bounded-gradient reconstruction; classical differentiation comes from genuine weak-to-classical mollification. No scalar representative, trace, closed jet or regularity certificate is supplied. All coefficient, domain and original tested-equation hypotheses are those of the checked halfball gradient theorem. Mathlib/PDEAtlas/project proofs reused with attribution. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace
open scoped ENNReal NNReal Sobolev InnerProductSpace Topology
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩

theorem exists_actual_flat_linear_boundary_ambient_scalar_C1
    {q : ℝ≥0∞} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < m+1 then Inequalities.pStar (m+1) 2 else 4 : ℝ≥0))
    (P0 : EuclideanSpace ℝ (Fin (m+1))) (hP0 : P0 ∈ HalfSpace.boundary (m+1))
    {R α Λ : ℝ} (hR : 0 < R) (hα : 0 < α) (hΛ : 0 ≤ Λ)
    {K M γ : ℝ≥0} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (A : Fin (m+1) → Fin (m+1) → EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hA : ∀ i j,HolderOnWith K γ (A i j) (nativeClosedUpperBall P0 (4*R)))
    (hPos : ∀ y ∈ nativeClosedUpperBall P0 (4*R),Matrix.PosDef (fun i j => A i j y))
    (hAbound : ∀ y ∈ nativeClosedUpperBall P0 (4*R),∀ i j,‖A i j y‖ ≤ Λ)
    (hell : ∀ y ∈ nativeClosedUpperBall P0 (4*R),∀ ξ : Fin (m+1) → ℝ,
      α*∑ i,ξ i*ξ i ≤ ∑ i,∑ j,A i j y*ξ j*ξ i)
    (a : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
    (hArep : ∀ i j,(a i j : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] A i j)
    (U : H10SpaceOn (m+1) (HalfSpace.upper (m+1)))
    (F : Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (f : Fin (m+1) → EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hF : ∀ i,(F i : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] f i)
    (hf : ∀ i,HolderOnWith M γ (f i) (nativeClosedUpperBall P0 (4*R)))
    (hWeak : ∀ V : H10SpaceOn (m+1) (HalfSpace.upper (m+1)),
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∉ ball P0 (4*R) →
        wkpBaseCoordinateCLM (V : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) x=0) →
      variableCoeffForm (multiplicationCoefficientOperator a) U V =
        ∑ i,⟪F i,derivCoordCLM i V⟫_ℝ) :
    ∃ (r : ℝ) (η C : ℝ≥0)
      (v : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      (G : Fin (m+1) → EuclideanSpace ℝ (Fin (m+1)) → ℝ),
      0 < r ∧ r ≤ R/4096 ∧ 0 < η ∧ η < 1 ∧
      ContDiff ℝ 1 v ∧ HolderWith C η (fderiv ℝ v) ∧
      (∀ x ∈ HalfSpace.boundary (m+1) ∩ closedBall P0 r,v x=0) ∧
      (v =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1) ∩ ball P0 r)]
        wkpBaseCoordinateCLM (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))) ∧
      (∀ i,G i =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1) ∩ ball P0 r)]
        wkpCoordinateCLM (singleDerivIndex (m+1) i)
          (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))) ∧
      ∀ x ∈ HalfSpace.upper (m+1) ∩ ball P0 r,
        HasFDerivAt v (innerSL ℝ (WithLp.toLp 2 (fun i => G i x))) x := by
  classical
  obtain ⟨r0,η,C0,G0,hr0,hr0R,hη,hη1,hG0Cont,hG0AE,hG0Holder⟩ :=
    exists_actual_flat_linear_closed_gradient hq2 hq P0 hP0 hR hα hΛ hγ0 hγ1
      A hA hPos hAbound hell a hArep U F f hF hf hWeak
  obtain ⟨v0,G,K,hv0,hGCont,hv0Holder,hv0C1,hv0Face,hv0AE,hGAE,hDeriv,hGHolder⟩ :=
    exists_actual_C1_zero_face_scalar_of_closed_native_gradient
      U P0 hP0 hr0 η C0 G0 hG0Cont hG0AE hG0Holder
  let S : ℝ := r0/32
  let r : ℝ := r0/256
  let J := fun x : EuclideanSpace ℝ (Fin (m+1)) =>
    innerSL ℝ (WithLp.toLp 2 (fun i => G i x))
  have hJ : Continuous J := by dsimp only [J]; fun_prop
  have hJet := actual_closed_scalar_jet_of_actual_continuous_gradient
    v0 G hv0 hGCont P0 S C0 η hGHolder hDeriv
  have hlast : PDE.Common.lastIndex (n := m+1)=Fin.last m := by
    apply Fin.ext
    simp [PDE.Common.lastIndex]
  have hNormal : P0 (Fin.last m)=0 := by
    have hh : P0 (PDE.Common.lastIndex (n := m+1))=0 := hP0
    simpa only [hlast] using hh
  obtain ⟨v,C,hv,hEq,hvHolder,hvP⟩ :=
    exists_actual_ambient_C1_scalar_of_closed_halfspace_jet
      P0 hNormal S (by dsimp only [S]; positivity) v0 J hJ
      (((m+1 : ℕ) : ℝ≥0)*C0) η hη hη1 hJet.1 hJet.2
  have hEqCore : EqOn v v0 (closedBall P0 r ∩ {x | 0 ≤ x (Fin.last m)}) := by
    simpa only [S,r,show r0/32/8=r0/256 by ring] using hEq
  have hOpen : IsOpen (HalfSpace.upper (m+1) ∩ ball P0 r) :=
    (HalfSpace.isOpen_upper (m+1)).inter isOpen_ball
  have hSub : HalfSpace.upper (m+1) ∩ ball P0 r ⊆
      HalfSpace.upper (m+1) ∩ ball P0 S := by
    intro x hx
    exact ⟨hx.1,(ball_subset_ball (by dsimp only [r,S]; linarith only [hr0])) hx.2⟩
  have hEqOpen : EqOn v v0 (HalfSpace.upper (m+1) ∩ ball P0 r) := by
    intro x hx
    apply hEqCore
    refine ⟨ball_subset_closedBall hx.2,?_⟩
    have ht : 0 < x (PDE.Common.lastIndex (n := m+1)) := hx.1
    change 0 ≤ x (Fin.last m)
    simpa only [hlast] using ht.le
  refine ⟨r,η,C,v,G,by dsimp only [r]; positivity,?_,hη,hη1,hv,hvHolder,?_,?_,?_,?_⟩
  · dsimp only [r]
    linarith only [hr0R]
  · intro x hx
    have hxN : x (Fin.last m)=0 := by
      have hh : x (PDE.Common.lastIndex (n := m+1))=0 := hx.1
      simpa only [hlast] using hh
    rw [hEqCore ⟨hx.2,by change 0 ≤ x (Fin.last m); rw [hxN]⟩]
    apply hv0Face
    refine ⟨hx.1,?_⟩
    have hd : dist x P0 ≤ r := hx.2
    change dist x P0 < S
    dsimp only [r,S] at *
    linarith only [hd,hr0]
  · have hAE : v =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1) ∩ ball P0 r)] v0 :=
      (ae_restrict_mem hOpen.measurableSet).mono fun x hx => hEqOpen hx
    exact hAE.trans (hv0AE.filter_mono (ae_mono (domainMeasure_le hSub)))
  · intro i
    exact (hGAE i).filter_mono (ae_mono (domainMeasure_le hSub))
  · intro x hx
    have hGerm : v =ᶠ[𝓝 x] v0 := by
      filter_upwards [hOpen.mem_nhds hx] with y hy
      exact hEqOpen hy
    exact (hDeriv x (hSub hx)).congr_of_eventuallyEq hGerm

end WeightedCalderon.CriticalRegularity
