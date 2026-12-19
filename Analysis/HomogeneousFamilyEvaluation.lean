module

public import HomogeneousPointBound
public import Mathlib.Analysis.InnerProductSpace.Dual

/-! Genuine bounded point readout and Hilbert Riesz representatives for
an actual continuous-linear family of homogeneous tensor solutions.
Smooth representatives and the point/L2 estimate are constructed from
proved local elliptic regularity. Only the literal tested homogeneous
PDE is required of the family; no representative/evaluation/norm bound
is supplied as a certificate. This is a local building block for Green
rows, not a global kernel theorem. Reuse: Mathlib Riesz, PDEAtlas regularity;
the local harmonic-readout/Riesz construction is also used in the attributed
OpenAI Calderon HarmonicRieszPoint proof (BSD-3-Clause, Cârstea/Oksanen,
commit 606ebcb3305a1780744151f8455e6ab81243e8fc).
New tensor-specific bridge: Codex AI. -/

@[expose] public section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace WeightedCalderon.LinearizedLocal

open MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Sobolev Topology Distributions

variable {n : ℕ} [NeZero n]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

 theorem exists_homogeneous_family_evaluation
    (V : Set (Space n)) (hV : IsOpen V)
    (p c C δ N : ℝ) (hp : 1 < p) (hc : 0 < c) (hC : 0 ≤ C) (hδ : 0 < δ) (hN : 0 < N)
    (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ V) (ha : ContDiffOn ℝ (⊤ : ℕ∞) a V)
    (hlo : ∀ x ∈ V, c ≤ γ x) (hhi : ∀ x ∈ V, γ x ≤ C)
    (halo : ∀ x ∈ V, δ ≤ ‖a x‖) (hahi : ∀ x ∈ V, ‖a x‖ ≤ N)
    (E : X →L[ℝ] H¹(V))
    (hE : ∀ z : X, ∀ φ : TestFunctionOn n V,
      (∫ y, ⟪fluxDerivative p (γ y) (a y) (wkpGradientCLM (E z) y),
        gradient φ.1.toFun y⟫_ℝ ∂SobolevSpace.domainMeasure n V) = 0)
    (x : Space n) (hx : x ∈ V) :
    ∃ e : X →L[ℝ] ℝ, ∀ (z : X) (f : Space n → ℝ),
      ContDiffOn ℝ (⊤ : ℕ∞) f V →
      f =ᵐ[SobolevSpace.domainMeasure n V] (wkpBaseCoordinateCLM (E z) : Space n → ℝ) →
      e z = f x := by
  have hsmooth (z : X) : ∃ f : Space n → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) f V ∧
      f =ᵐ[SobolevSpace.domainMeasure n V] (wkpBaseCoordinateCLM (E z) : Space n → ℝ) := by
    apply exists_smooth_representative_of_tested_tensor V hV p c C δ N hp hc hC hδ hN
      γ a hγ ha hlo hhi halo hahi 0 (fun _ => 0) contDiffOn_const
      (Lp.coeFn_zero ℝ 2 (SobolevSpace.domainMeasure n V)) (E z)
    intro φ
    rw [hE z φ]
    symm
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero ℝ 2 (SobolevSpace.domainMeasure n V)] with y hy
    simp only [hy,Pi.zero_apply,zero_mul]
  choose f hf hbase using hsmooth
  let l : X →ₗ[ℝ] ℝ :=
    { toFun := fun z => f z x
      map_add' := fun u v => by
        have hadd : wkpBaseCoordinateCLM (E (u+v)) =
            wkpBaseCoordinateCLM (E u)+wkpBaseCoordinateCLM (E v) := by rw [map_add,map_add]
        have heq : f (u+v) =ᵐ[SobolevSpace.domainMeasure n V] f u+f v := by
          have hh := hbase (u+v)
          rw [hadd] at hh
          exact hh.trans ((Lp.coeFn_add _ _).trans ((hbase u).symm.add (hbase v).symm))
        exact Measure.eqOn_open_of_ae_eq heq hV (hf (u+v)).continuousOn
          ((hf u).continuousOn.add (hf v).continuousOn) hx
      map_smul' := fun b u => by
        have hsmul : wkpBaseCoordinateCLM (E (b • u)) = b • wkpBaseCoordinateCLM (E u) :=
          by rw [map_smul,map_smul]
        have heq : f (b • u) =ᵐ[SobolevSpace.domainMeasure n V] b • f u := by
          have hh := hbase (b • u)
          rw [hsmul] at hh
          exact hh.trans ((Lp.coeFn_smul b _).trans ((hbase u).symm.const_smul b))
        exact Measure.eqOn_open_of_ae_eq heq hV (hf (b • u)).continuousOn
          ((hf u).continuousOn.const_smul b) hx }
  obtain ⟨B,hB,hpoint⟩ := exists_homogeneous_point_bound V hV p c C δ N hp hc hC hδ hN
    γ a hγ ha hlo hhi halo hahi x hx
  let L : X →L[ℝ] DerivLp n 2 V := wkpBaseCoordinateCLM.comp E
  have hnorm (z : X) : ‖l z‖ ≤ (B*‖L‖)*‖z‖ := by
    calc
      ‖l z‖ ≤ B * ‖wkpBaseCoordinateCLM (E z)‖ :=
        hpoint (E z) (f z) (hf z) (hbase z).symm (hE z)
      _ ≤ B * (‖L‖*‖z‖) := mul_le_mul_of_nonneg_left (L.le_opNorm z) hB.le
      _ = _ := by ring
  refine ⟨l.mkContinuous (B*‖L‖) hnorm,?_⟩
  intro z g hg hgb
  exact Measure.eqOn_open_of_ae_eq ((hbase z).trans hgb.symm) hV
    (hf z).continuousOn hg.continuousOn hx

end WeightedCalderon.LinearizedLocal

end
