module
public import ActualOriginalLocalBoundaryGradientHolder
public import ActualFlatBoundaryPatchGeometry
public import HolderClosureExtension
import Mathlib.Tactic

/-! Actual flat-boundary linear regularity from the ORIGINAL local Dirichlet
PDE. The compact boundary centres, all radial data, every shifted local test
equation, physical projected feet and interior rooms are constructed. No
gradient representative, trace, Holder or convergence certificate is supplied.
The final actual gradient extends Holder continuously to the true halfball
closure, with unchanged exponent/constant. Constants may depend on the state.
Mathlib/PDEAtlas and independently reviewed project proofs attributed.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace
open scoped ENNReal NNReal Sobolev InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩

def nativeClosedUpperBall {n : ℕ} [Fact (0 < n)]
    (P : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {y | 0 ≤ y (PDE.Common.lastIndex (n := n))} ∩ ball P R

theorem exists_actual_flat_linear_boundary_gradient
    {q : ℝ≥0∞} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < m+1 then Inequalities.pStar (m+1) 2 else 4 : ℝ≥0))
    (P0 : EuclideanSpace ℝ (Fin (m+1))) (hP0 : P0 ∈ HalfSpace.boundary (m+1))
    {R α Λ : ℝ} (hR : 0 < R) (hα : 0 < α) (hΛ : 0 ≤ Λ)
    {K M γ : ℝ≥0} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (A : Fin (m+1) → Fin (m+1) → EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hA : ∀ i j,HolderOnWith K γ (A i j) (nativeClosedUpperBall P0 (4*R)))
    (hPos : ∀ y ∈ nativeClosedUpperBall P0 (4*R),
      Matrix.PosDef (fun i j => A i j y))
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
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x ∉ ball P0 (4*R) →
          wkpBaseCoordinateCLM (V : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) x=0) →
      variableCoeffForm (multiplicationCoefficientOperator a) U V =
        ∑ i,⟪F i,derivCoordCLM i V⟫_ℝ) :
    ∃ (r : ℝ) (η C : ℝ≥0)
      (G : Fin (m+1) → EuclideanSpace ℝ (Fin (m+1)) → ℝ),
      0 < r ∧ r ≤ R/16 ∧ 0 < η ∧ η < 1 ∧
      (∀ i,ContinuousOn (G i) (HalfSpace.upper (m+1) ∩ ball P0 R)) ∧
      (∀ i,G i =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1) ∩ ball P0 R)]
        wkpCoordinateCLM (singleDerivIndex (m+1) i)
          (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))) ∧
      ∀ i,HolderOnWith C η (G i) (HalfSpace.upper (m+1) ∩ ball P0 r) := by
  classical
  let Kset := nativeFlatBoundaryPatch P0 R
  let Ω := HalfSpace.upper (m+1) ∩ ball P0 R
  have hKFace : Kset ⊆ HalfSpace.boundary (m+1) := inter_subset_left
  have hKRoom : Kset ⊆ nativeClosedUpperBall P0 (4*R) := by
    intro P hP
    have hNormal : P (PDE.Common.lastIndex (n := m+1))=0 := hP.1
    refine ⟨by change 0 ≤ P (PDE.Common.lastIndex (n := m+1)); rw [hNormal],?_⟩
    have hh : dist P P0 ≤ R := hP.2
    change dist P P0 < 4*R
    linarith only [hh,hR]
  have hKCompact : IsCompact Kset := nativeFlatBoundaryPatch_isCompact P0 R
  have hCont : ContinuousOn (fun P => (fun i j => A i j P :
      Matrix (Fin (m+1)) (Fin (m+1)) ℝ)) Kset := by
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro j
    exact ((hA i j).continuousOn hγ0).mono hKRoom
  have hP0K : P0 ∈ Kset := ⟨hP0,mem_closedBall_self hR.le⟩
  have hBall (P : EuclideanSpace ℝ (Fin (m+1))) (hP : P ∈ Kset) :
      ball P R ⊆ ball P0 (4*R) := by
    intro y hy
    have hh := dist_triangle y P P0
    have hPy : dist y P < R := hy
    have hPP0 : dist P P0 ≤ R := hP.2
    change dist y P0 < 4*R
    linarith only [hh,hPy,hPP0,hR]
  have hlast : PDE.Common.lastIndex (n := m+1)=Fin.last m := by
    apply Fin.ext
    simp [PDE.Common.lastIndex]
  have hRadialA : ∀ z : EuclideanSpace ℝ (Fin m),joinTangentialNormal (z,0) ∈ Kset →
      ∀ i j,∀ y ∈ {y : EuclideanSpace ℝ (Fin (m+1)) | 0 ≤ y (Fin.last m)} ∩
        ball (joinTangentialNormal (z,0)) R,
      ‖A i j y-A i j (joinTangentialNormal (z,0))‖ ≤
        (K : ℝ)*dist y (joinTangentialNormal (z,0))^(γ : ℝ) := by
    intro z hz i j y hy
    have hyW : y ∈ nativeClosedUpperBall P0 (4*R) :=
      ⟨by simpa only [hlast] using hy.1,hBall _ hz hy.2⟩
    simpa only [dist_eq_norm] using (hA i j).dist_le hyW (hKRoom hz)
  have hRadialF : ∀ z : EuclideanSpace ℝ (Fin m),joinTangentialNormal (z,0) ∈ Kset →
      ∀ i,∀ y ∈ {y : EuclideanSpace ℝ (Fin (m+1)) | 0 ≤ y (Fin.last m)} ∩
        ball (joinTangentialNormal (z,0)) R,
      ‖f i y-f i (joinTangentialNormal (z,0))‖ ≤
        (M : ℝ)*dist y (joinTangentialNormal (z,0))^(γ : ℝ) := by
    intro z hz i y hy
    have hyW : y ∈ nativeClosedUpperBall P0 (4*R) :=
      ⟨by simpa only [hlast] using hy.1,hBall _ hz hy.2⟩
    simpa only [dist_eq_norm] using (hf i).dist_le hyW (hKRoom hz)
  have hLocal : ∀ z : EuclideanSpace ℝ (Fin m),joinTangentialNormal (z,0) ∈ Kset →
      ∀ V : H10SpaceOn (m+1) (HalfSpace.upper (m+1)),
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x ∉ ball (joinTangentialNormal (z,0)) R →
          wkpBaseCoordinateCLM (V : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) x=0) →
      variableCoeffForm (multiplicationCoefficientOperator a) U V =
        ∑ i,⟪F i,derivCoordCLM i V⟫_ℝ := by
    intro z hz V hV
    apply hWeak V
    filter_upwards [hV] with x hx hnot
    exact hx (fun h => hnot (hBall _ hz h))
  have hΩ : IsOpen Ω := (HalfSpace.isOpen_upper (m+1)).inter isOpen_ball
  have hΩU : Ω ⊆ HalfSpace.upper (m+1) := inter_subset_left
  have hΩRoom : Ω ⊆ nativeClosedUpperBall P0 (4*R) := by
    intro x hx
    have ht : 0 < x (PDE.Common.lastIndex (n := m+1)) := hx.1
    refine ⟨ht.le,?_⟩
    exact (ball_subset_ball (by linarith only [hR] : R ≤ 4*R)) hx.2
  obtain ⟨ρ,η,C,G,hρ,hρQuarter,hη,hη1,hGCont,hGAE,hHolder⟩ :=
    exists_actual_original_local_boundary_gradient_holder
      hq2 hq A Kset hKCompact hCont (fun P hP => hPos P (hKRoom hP))
      K M γ hγ0 hγ1 hR hRadialA hKFace P0 hP0 hP0K hα hΛ
      a hArep U F f hF hRadialF hLocal Ω hΩ hΩU inter_subset_right
      (fun i j => (hA i j).mono hΩRoom)
      (fun y hy => hAbound y (hΩRoom hy)) (fun y hy => hell y (hΩRoom hy))
      (fun i => (hf i).mono hΩRoom)
  let r := min (ρ/2) (R/16)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hrR : r ≤ R/16 := min_le_right _ _
  have hrρ : r ≤ ρ/2 := min_le_left _ _
  refine ⟨r,η,C,G,hr,hrR,hη,hη1,hGCont,hGAE,?_⟩
  apply hHolder (HalfSpace.upper (m+1) ∩ ball P0 r) inter_subset_left
  · exact native_flat_patch_feet_subset P0 hP0 (by linarith only [hrR,hR] : 2*r ≤ R)
  · intro x hx
    exact (native_flat_patch_height_le_radius P0 x hP0 hx.2).trans
      (by linarith only [hrρ,hρ])
  · intro x hx
    exact native_flat_patch_interior_half_height_room P0 hP0 hR
      (by linarith only [hrR,hR] : 4*r ≤ R) x hx
  · intro x hx y hy
    exact (native_flat_patch_diameter P0 x y hx.2 hy.2).trans (by linarith only [hrρ])

theorem exists_actual_flat_linear_closed_gradient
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
      (G : Fin (m+1) → EuclideanSpace ℝ (Fin (m+1)) → ℝ),
      0 < r ∧ r ≤ R/16 ∧ 0 < η ∧ η < 1 ∧
      (∀ i,ContinuousOn (G i) (closure (HalfSpace.upper (m+1) ∩ ball P0 r))) ∧
      (∀ i,G i =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1) ∩ ball P0 r)]
        wkpCoordinateCLM (singleDerivIndex (m+1) i)
          (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))) ∧
      ∀ i,HolderOnWith C η (G i) (closure (HalfSpace.upper (m+1) ∩ ball P0 r)) := by
  classical
  obtain ⟨r,η,C,G,hr,hrR,hη,hη1,hGCont,hGAE,hGHolder⟩ :=
    exists_actual_flat_linear_boundary_gradient hq2 hq P0 hP0 hR hα hΛ hγ0 hγ1
      A hA hPos hAbound hell a hArep U F f hF hf hWeak
  let S := HalfSpace.upper (m+1) ∩ ball P0 r
  have hSΩ : S ⊆ HalfSpace.upper (m+1) ∩ ball P0 R :=
    by
      intro x hx
      exact ⟨hx.1,(ball_subset_ball (by linarith only [hrR,hR] : r ≤ R)) hx.2⟩
  have hEach (i : Fin (m+1)) :
      ∃ Gi : EuclideanSpace ℝ (Fin (m+1)) → ℝ,
        ContinuousOn Gi (closure S) ∧ EqOn Gi (G i) S ∧ HolderOnWith C η Gi (closure S) :=
    exists_actual_holder_extension_to_closure (G i) S C η hη (hGHolder i)
  choose Gi hGiCont hGiEq hGiHolder using hEach
  refine ⟨r,η,C,Gi,hr,hrR,hη,hη1,hGiCont,?_,hGiHolder⟩
  intro i
  have hAE : Gi i =ᵐ[domainMeasure (m+1) S] G i :=
    (ae_restrict_mem ((HalfSpace.isOpen_upper (m+1)).inter isOpen_ball).measurableSet).mono
      (fun x hx => hGiEq i hx)
  exact hAE.trans ((hGAE i).filter_mono (ae_mono (domainMeasure_le hSΩ)))

end WeightedCalderon.CriticalRegularity
