module
public import ActualBoundaryC2HolderTopology
import Mathlib.Tactic
/-! Exact norm of the ACTUAL scalar/function difference in the full C2,alpha
spaces. The Holder seminorm is that of the true second derivative of f-h.
This connects bounded atlas norm comparisons to the actual metric topology.
Codex AI; actual jet linearity reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set
open scoped NNReal ContDiff BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem actual_C2_holder_affine_zero {a : ℝ≥0}
    (f h : ActualBoundedC2Holder (E := E) (F := F) a) :
    actualC2HolderAffine f h 0=f := by
  apply Subtype.ext
  change f.1+0 • h.1=f.1
  simp only [zero_smul,add_zero]

theorem actual_C2_holder_affine_jet {a : ℝ≥0}
    (f h : ActualBoundedC2Holder (E := E) (F := F) a) (t : ℝ) (j : Fin 3) :
    actualC2HolderJet (actualC2HolderAffine f h t) j=
      actualC2HolderJet f j+t • actualC2HolderJet h j := by
  have hh := actualC2HolderAffine_jet_difference f h t 0 j
  rw [actual_C2_holder_affine_zero,sub_zero] at hh
  apply BoundedContinuousFunction.ext
  intro x
  have hx := congrArg (fun q : E →ᵇ E [×(j : ℕ)]→L[ℝ] F => q x) hh
  change (actualC2HolderJet (actualC2HolderAffine f h t) j) x-
    (actualC2HolderJet f j) x=t • (actualC2HolderJet h j) x at hx
  change (actualC2HolderJet (actualC2HolderAffine f h t) j) x=
    (actualC2HolderJet f j) x+t • (actualC2HolderJet h j) x
  exact (sub_eq_iff_eq_add.mp hx).trans
    (add_comm (t • (actualC2HolderJet h j) x) ((actualC2HolderJet f j) x))

theorem actual_C2_holder_difference_norm {a : ℝ≥0}
    (f h : ActualBoundedC2Holder (E := E) (F := F) a) :
    actualC2HolderNorm (actualC2HolderAffine f h (-1))=dist f h := by
  have hJ (j : Fin 3) : actualC2HolderJet (actualC2HolderAffine f h (-1)) j=
      actualC2HolderJet f j-actualC2HolderJet h j := by
    rw [actual_C2_holder_affine_jet]
    apply BoundedContinuousFunction.ext
    intro x
    change (actualC2HolderJet f j) x+(-1 : ℝ) • (actualC2HolderJet h j) x=
      (actualC2HolderJet f j) x-(actualC2HolderJet h j) x
    simp only [neg_one_smul,sub_eq_add_neg]
  have hRaw : iteratedFDeriv ℝ 2 (actualC2HolderAffine f h (-1)).1=
      fun x => iteratedFDeriv ℝ 2 f.1 x-iteratedFDeriv ℝ 2 h.1 x := by
    funext x
    exact congrArg (fun q : E →ᵇ E [×2]→L[ℝ] F => q x) (hJ (2 : Fin 3))
  have hDist (j : Fin 3) : dist (actualC2HolderJet f j) (actualC2HolderJet h j)=
      ‖actualC2HolderJet (actualC2HolderAffine f h (-1)) j‖ := by
    letI : NormedAddCommGroup (E [×(j : ℕ)]→L[ℝ] F) := inferInstance
    letI : NormedSpace ℝ (E [×(j : ℕ)]→L[ℝ] F) := inferInstance
    letI : NormedAddCommGroup (E →ᵇ E [×(j : ℕ)]→L[ℝ] F) :=
      BoundedContinuousFunction.instNormedAddCommGroup
    rw [dist_eq_norm,hJ]
  change actualC2HolderNorm _=actualC2HolderDistance f h
  dsimp only [actualC2HolderNorm,actualC2HolderDistance]
  rw [hRaw]
  simp_rw [hDist]

theorem actual_boundary_C2_holder_difference_norm
    {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))}
    [A : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) Ω] {a : ℝ≥0}
    (f h : ActualBoundaryC2Holder (A := A) (Ω := Ω) a) :
    actualBoundaryC2HolderNorm (actualBoundaryC2HolderAffine f h (-1))=dist f h := by
  change (∑ i : Fin A.N,actualC2HolderNorm
      (actualBoundaryC2HolderFrame (actualBoundaryC2HolderAffine f h (-1)) i))=
        ∑ i : Fin A.N,dist (actualBoundaryC2HolderFrame f i) (actualBoundaryC2HolderFrame h i)
  simp_rw [actualBoundaryC2HolderAffine_frame,actual_C2_holder_difference_norm]

end WeightedCalderon.CriticalRegularity
