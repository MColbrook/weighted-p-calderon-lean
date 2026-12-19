module
public import ActualNativeLocalClassicalGradient
public import ActualFiniteScalarGradientHolder
public import PDE.FDeriv.Operators
/-! A true local ambient tangent SCALAR reading supplies the actual native
tangent-state gradient and its finite Holder jets. The original native
base is its real classical tangential derivative only AE; actual scalar
continuity and genuine native restriction/weak uniqueness derive the
gradient on the smaller OPEN halfball. No unknown Hessian, global higher
reading or differentiated PDE is assumed. Codex AI; attributed
reviewed Riesz/curry scalar-gradient and native classical-base proofs. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace
open scoped ContDiff ENNReal Sobolev NNReal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩
local notation "X" => EuclideanSpace ℝ (Fin (m+1))
local notation "Ω" => HalfSpace.upper (m+1)

theorem exists_actual_tangent_state_gradient_of_finite_scalar_reading
    (k : ℕ) (P : X) (R : ℝ) (hR : 0 < R) (j : Fin (m+1))
    (w : X → ℝ) (T : WkpSpaceOn (m+1) 1 2 Ω)
    (hBase : (wkpBaseCoordinateCLM T : X → ℝ)
      =ᵐ[domainMeasure (m+1) Ω] PDE.partialDeriv j w)
    (θ : X → ℝ) (hθ : ContDiff ℝ (k+1) θ) (C a : ℝ≥0)
    (hTop : HolderOnWith C a (iteratedFDeriv ℝ (k+1) θ)
      (closedBall P R∩{x | 0 ≤ x (Fin.last m)}))
    (hEq : EqOn θ (fun x => gradient w x j)
      (closedBall P R∩{x | 0 ≤ x (Fin.last m)})) :
    ∃ G : X → X,G=gradient θ ∧ ContDiff ℝ k G ∧
      HolderOnWith C a (iteratedFDeriv ℝ k G)
        (closedBall P R∩{x | 0 ≤ x (Fin.last m)}) ∧
      ((wkpBaseCoordinateCLM T : X → ℝ)
        =ᵐ[domainMeasure (m+1) (Ω∩ball P (R/2))] θ) ∧
      ((wkpGradientCLM T : X → X)
        =ᵐ[domainMeasure (m+1) (Ω∩ball P (R/2))] G) := by
  let S := Ω∩ball P (R/2)
  have hS : IsOpen S := (HalfSpace.isOpen_upper (m+1)).inter isOpen_ball
  have hSK : S ⊆ closedBall P R∩{x : X | 0 ≤ x (Fin.last m)} := by
    intro x hx
    refine ⟨?_,?_⟩
    · have hd : dist x P < R/2 := hx.2
      change dist x P ≤ R
      linarith only [hd,hR]
    · have hu := hx.1
      change 0 < x (PDE.Common.lastIndex (n := m+1)) at hu
      simpa [PDE.Common.lastIndex,Fin.last] using hu.le
  have hμ : domainMeasure (m+1) S ≤ domainMeasure (m+1) Ω :=
    domainMeasure_le inter_subset_left
  have hBaseθ : (wkpBaseCoordinateCLM T : X → ℝ)
      =ᵐ[domainMeasure (m+1) S] θ := by
    filter_upwards [hBase.filter_mono (ae_mono hμ),ae_restrict_mem hS.measurableSet]
      with x hx hxS
    have hθx : θ x=PDE.partialDeriv j w x := by
      simpa only [PDE.gradient_apply_eq_partialDeriv] using hEq (hSK hxS)
    exact hx.trans hθx.symm
  have hGrad := actual_native_local_H1_gradient_of_classical_base
    hS inter_subset_left T θ ((hθ.of_le (by simp)).contDiffOn) hBaseθ
  obtain ⟨hG,hGT⟩ := actual_finite_scalar_gradient_holder k
    (closedBall P R∩{x : X | 0 ≤ x (Fin.last m)}) θ hθ C a hTop
  exact ⟨gradient θ,rfl,hG,hGT,hBaseθ,hGrad⟩

end WeightedCalderon.CriticalRegularity
