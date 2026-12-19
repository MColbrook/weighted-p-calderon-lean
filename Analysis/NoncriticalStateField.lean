module

public import NoncriticalFluxDifferentiation
public import PDE.Elliptic.Regularity.Quasilinear.Interior.HigherOrder.Bootstrap.AutonomousSmooth

/-! The actual finite autonomous state (x,u,Du), with Du Mathlib's
canonical gradient. A C2 scalar field produces a C1 state, and the coordinate
projections are actual continuous linear maps. The Sobolev gain exponent
needed by the attributed PDEAtlas bootstrap is constructed in every positive
dimension; no higher regularity conclusion is an input field.
-/

@[expose] public section

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WeightedCalderon.NonlinearRegularity

open MeasureTheory Set PDE SobolevSpace
open scoped InnerProductSpace Gradient ENNReal NNReal

variable {n : ℕ}

abbrev StateIndex (n : ℕ) := Fin n ⊕ (Unit ⊕ Fin n)

def noncriticalState (u : E n → ℝ) (x : E n) : StateIndex n → ℝ :=
  Sum.elim (fun i => x i) (Sum.elim (fun _ => u x) (fun i => (∂[i] u) x))

def statePosition : (StateIndex n → ℝ) →L[ℝ] E n :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (.inl i)))

def stateGradient : (StateIndex n → ℝ) →L[ℝ] E n :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (.inr (.inr i))))

def stateValue : (StateIndex n → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (.inr (.inl ()))

@[simp] theorem statePosition_noncriticalState (u : E n → ℝ) (x : E n) :
    statePosition (noncriticalState u x) = x := by
  ext i
  rfl

@[simp] theorem stateValue_noncriticalState (u : E n → ℝ) (x : E n) :
    stateValue (noncriticalState u x) = u x := rfl

@[simp] theorem stateGradient_noncriticalState (u : E n → ℝ) (x : E n) :
    stateGradient (noncriticalState u x) = ∇ u x := by
  ext i
  change (∂[i] u) x = ∇ u x i
  exact (gradient_apply_eq_partialDeriv u x i).symm

theorem noncriticalState_contDiffOn_one
    (Ω : Set (E n)) (hΩ : IsOpen Ω) (u : E n → ℝ) (hu : ContDiffOn ℝ 2 u Ω) :
    ContDiffOn ℝ 1 (noncriticalState u) Ω := by
  apply contDiffOn_pi.mpr
  intro l
  cases l with
  | inl i => exact (EuclideanSpace.proj i : E n →L[ℝ] ℝ).contDiff.contDiffOn
  | inr l =>
    cases l with
    | inl j => exact hu.of_le (by norm_num)
    | inr i =>
      intro x hx
      exact (contDiffAt_partialDeriv 1 (hu.contDiffAt (hΩ.mem_nhds hx)) i).contDiffWithinAt

theorem gradient_contDiffOn_one_of_contDiffOn_two
    (Ω : Set (E n)) (hΩ : IsOpen Ω) (u : E n → ℝ) (hu : ContDiffOn ℝ 2 u Ω) :
    ContDiffOn ℝ 1 (∇ u) Ω := by
  have h := (stateGradient (n := n)).contDiff.comp_contDiffOn (noncriticalState_contDiffOn_one Ω hΩ u hu)
  simpa only [Function.comp_def, stateGradient_noncriticalState] using h

theorem gradient_partialDeriv_symmetric
    (Ω : Set (E n)) (hΩ : IsOpen Ω) (u : E n → ℝ) (hu : ContDiffOn ℝ 2 u Ω)
    (x : E n) (hx : x ∈ Ω) (i k : Fin n) :
    (∂[k] (fun y => ∇ u y i)) x = (∂[i] (fun y => ∇ u y k)) x := by
  simp only [gradient_apply_eq_partialDeriv]
  exact partialDeriv_partialDeriv_comm_at k i (hu.contDiffAt (hΩ.mem_nhds hx))

theorem exists_bootstrap_exponent (hn : 0 < n) :
    ∃ q : ENNReal, 2 < q ∧ q ≤
      (if 2 < n then SobolevSpace.Inequalities.pStar n 2 else 4 : NNReal) := by
  by_cases hn2 : 2 < n
  · have hnR : (2 : ℝ) < (n : ℝ) := by exact_mod_cast hn2
    have hgt : (2 : NNReal) < SobolevSpace.Inequalities.pStar n 2 := by
      change (2 : ℝ) < ((SobolevSpace.Inequalities.pStar n 2 : NNReal) : ℝ)
      rw [SobolevSpace.Inequalities.pStar_coe (p := (2 : NNReal)) hn hnR]
      norm_num only [NNReal.coe_ofNat]
      apply (lt_div_iff₀ (sub_pos.mpr hnR)).mpr
      nlinarith
    refine ⟨(SobolevSpace.Inequalities.pStar n 2 : ENNReal), ?_, ?_⟩
    · exact_mod_cast hgt
    · simp [hn2]
  · exact ⟨4, by norm_num, by simp [hn2]⟩

end WeightedCalderon.NonlinearRegularity

end
