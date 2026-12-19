module

public import PatchedInverseKernel
public import PDE.Analysis.MeasureTheory.LocalRepresentative

/-! Local smooth extensions through each diagonal point glue over the
ENTIRE prescribed product window. The actual Euclidean diagonal is null;
PDEAtlas's genuine countable representative gluing then supplies a single
smooth extension, and full support identifies it pointwise off diagonal.
Reuse: Mathlib product integration and PDEAtlas LocalRepresentative,
Apache-2.0. New proof: Codex AI. -/

@[expose] public section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace WeightedCalderon.GreenSource
open MeasureTheory Filter Set
open WeightedCalderon.WeakProblem
open WeightedCalderon.SuperquadraticSource (regularOffDiagonal regularOffDiagonal_isOpen)
open scoped Topology

variable {n : ℕ} [NeZero n]

 theorem euclidean_ae_off_diagonal :
    ∀ᵐ z ∂(volume : Measure (Space n × Space n)), z.1 ≠ z.2 := by
  rw [Measure.volume_eq_prod]
  apply (Measure.ae_prod_iff_ae_ae (isOpen_ne_fun continuous_fst continuous_snd).measurableSet).mpr
  apply Eventually.of_forall
  intro x
  have hy : ∀ᵐ y ∂(volume : Measure (Space n)), y ≠ x := by simp [ae_iff]
  exact hy.mono fun y hy => hy.symm

 theorem exists_global_smooth_extension_off_diagonal
    (W : Set (Space n)) (hW : IsOpen W) (f : Space n × Space n → ℝ)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (regularOffDiagonal W))
    (hdiag : ∀ q ∈ W, ∃ Q : Set (Space n), IsOpen Q ∧ q ∈ Q ∧ Q ⊆ W ∧
      ∃ H : Space n × Space n → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) H (Q ×ˢ Q) ∧
        ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → f (x,y) = H (x,y)) :
    ∃ H : Space n × Space n → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) H (W ×ˢ W) ∧
      ∀ x ∈ W, ∀ y ∈ W, x ≠ y → f (x,y) = H (x,y) := by
  obtain ⟨H,hH,hHae⟩ : ∃ H : Space n × Space n → ℝ,
      (∀ z ∈ W ×ˢ W, ContDiffAt ℝ (⊤ : ℕ∞) H z) ∧ H =ᵐ[volume.restrict (W ×ˢ W)] f := by
    apply MeasureTheory.exists_contDiffAt_ae_eq_of_locally (μ := (volume : Measure (Space n × Space n)))
    intro z hz
    by_cases hne : z.1 ≠ z.2
    · refine ⟨regularOffDiagonal W,regularOffDiagonal_isOpen W hW,⟨hz.1,hz.2,hne⟩,
        (fun _ h => ⟨h.1,h.2.1⟩),f,hf,Filter.EventuallyEq.rfl⟩
    · have heq : z.1 = z.2 := not_not.mp hne
      obtain ⟨Q,hQ,hqQ,hQW,J,hJ,hfJ⟩ := hdiag z.1 hz.1
      refine ⟨Q ×ˢ Q,hQ.prod hQ,⟨hqQ,heq ▸ hqQ⟩,(fun _ h => ⟨hQW h.1,hQW h.2⟩),J,hJ,?_⟩
      filter_upwards [ae_restrict_mem (hQ.prod hQ).measurableSet,
        ae_restrict_of_ae (euclidean_ae_off_diagonal (n := n))] with q hq hne
      exact (hfJ q.1 hq.1 q.2 hq.2 hne).symm
  have hHon : ContDiffOn ℝ (⊤ : ℕ∞) H (W ×ˢ W) := fun z hz => (hH z hz).contDiffWithinAt
  have hsub : regularOffDiagonal W ⊆ W ×ˢ W := fun z hz => ⟨hz.1,hz.2.1⟩
  have hEq : EqOn H f (regularOffDiagonal W) :=
    Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset hsub hHae)
      (regularOffDiagonal_isOpen W hW) (hHon.continuousOn.mono hsub) hf.continuousOn
  exact ⟨H,hHon,fun x hx y hy hxy => (hEq ⟨hx,hy,hxy⟩).symm⟩

end WeightedCalderon.GreenSource
end
