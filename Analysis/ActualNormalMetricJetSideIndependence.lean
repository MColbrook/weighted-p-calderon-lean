module
public import HalfspaceSmoothJetJoin
public import ProductAmbientNormalChart
public import Proof.CalderonN.MetricPullback
/-! For actual smooth model fields, the closed lower/upper one-sided jets
at the flat face are the SAME actual Frechet jets. Thus the signed normal
coordinate convention used by the common-paste proof does not strengthen
the paper's inward-normal jet equality. No arbitrary jet certificate.
The true covariant normal-coordinate metric map is globally smooth even
where the total chart is not invertible; positivity is only needed on its
actual chart room. Codex AI, reusing actual Mathlib
within/ambient derivative equality and pinned metric-Jacobian calculus. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN WeightedCalderon.InterfaceGluing
open CalderonPatch.BoundaryLayer
open scoped ContDiff Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_face_iterated_derivative_lower_eq_upper
    {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (f : P×ℝ → F) (hf : ContDiff ℝ ∞ f) (y : P) :
    iteratedFDerivWithin ℝ k f (lowerHalfSpace P) (y,0)=
      iteratedFDerivWithin ℝ k f (upperJetHalfSpace P) (y,0) := by
  have hk : ContDiffAt ℝ k f (y,0) := hf.contDiffAt.of_le (by simp)
  have hl : (y,(0 : ℝ))∈lowerHalfSpace P := ⟨mem_univ _,le_rfl⟩
  have hu : (y,(0 : ℝ))∈upperJetHalfSpace P := ⟨mem_univ _,le_rfl⟩
  exact (iteratedFDerivWithin_eq_iteratedFDeriv
    uniqueDiffOn_lowerHalfSpace hk hl).trans
    (iteratedFDerivWithin_eq_iteratedFDeriv
      uniqueDiffOn_upperJetHalfSpace hk hu).symm

theorem actual_smooth_normal_jets_lower_iff_upper
    {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f g : P×ℝ → F) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (O : Set P) :
    (∀ (k : ℕ) (y : P),y∈O →
      iteratedFDerivWithin ℝ k f (lowerHalfSpace P) (y,0) (fun _ => (0,1))=
      iteratedFDerivWithin ℝ k g (lowerHalfSpace P) (y,0) (fun _ => (0,1))) ↔
    (∀ (k : ℕ) (y : P),y∈O →
      iteratedFDerivWithin ℝ k f (upperJetHalfSpace P) (y,0) (fun _ => (0,1))=
      iteratedFDerivWithin ℝ k g (upperJetHalfSpace P) (y,0) (fun _ => (0,1))) := by
  constructor
  · intro h k y hy
    rw [←actual_face_iterated_derivative_lower_eq_upper k f hf y,
      ←actual_face_iterated_derivative_lower_eq_upper k g hg y]
    exact h k y hy
  · intro h k y hy
    rw [actual_face_iterated_derivative_lower_eq_upper k f hf y,
      actual_face_iterated_derivative_lower_eq_upper k g hg y]
    exact h k y hy

theorem actual_covariant_normal_metric_map_contDiff
    {m : ℕ} (g : MetricField (m+1)) (hg : SmoothMetric univ g)
    (e : OpenPartialHomeomorph (X m×ℝ) (X (m+1)))
    (he : ContDiff ℝ ∞ e) :
    ContDiff ℝ ∞ (fun q : X m×ℝ =>
      pullbackMetric g (ambientNormalChart e) (signedLayerCoordinates q)) := by
  let F := ambientNormalChart e
  have hF : ContDiff ℝ ∞ F := ambientNormalChart_smooth e he
  have hRaw : ContDiff ℝ ∞ (pullbackMetric g F) := by
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    simp only [pullbackMetric,Matrix.mul_apply,Matrix.transpose_apply]
    exact ContDiff.sum fun a _ => (ContDiff.sum fun b _ =>
      (contDiff_coordinateJacobian_entry F hF b i).mul
        ((contDiffOn_univ.mp (hg.1 b a)).comp hF)).mul
          (contDiff_coordinateJacobian_entry F hF a j)
  exact hRaw.comp signedLayerCoordinates.contDiff

end WeightedCalderon.GreenSource
