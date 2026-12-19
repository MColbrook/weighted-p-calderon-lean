module

public import NativeH2FirstFieldLimit
public import NativeH1CutoffEnergyBound
public import NativeCutoffRestrictionIdentity

/-!
# Actual H2 limit from genuine uniformly elliptic first-field weak PDEs

Every approximating first-field satisfies its true native weak equation.
Displayed coefficient, source and base-coordinate budgets give the full
actual cutoff H1 norm by the proved energy theorem, without an assumed
H1/gradient estimate. A cutoff genuinely equal to one on the inner open
set identifies the restricted graphs. Strong true L2 base convergence
and genuine native reflexive closure then construct all H1 first fields
of the original graph; actual weak-derivative assembly gives H2.
The original capped noncritical annulus construction supplies the
structural equation/cap/convergence inputs in the subsequent source
specialization; no H2 conclusion is a theorem field or premise.
New proof: Codex AI; reused actual PDE/graph
compactness and pinned native assembly attributions remain in source.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set TopologicalSpace Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev Topology Distributions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

theorem exists_native_H2_of_uniform_weak_first_field_equations {n : ℕ} [Fact (0 < n)]
    {Ω N : Set (EuclideanSpace ℝ (Fin n))} [hΩ : SobolevSpace.Boundary.C1ExtensionAtlas n Ω]
    (hN : IsOpen N) (hsub : N ⊆ Ω)
    (U : WkpSpaceOn n 1 2 Ω) (T : Fin n → ℕ → WkpSpaceOn n 1 2 Ω)
    (A : ℕ → Fin n → Fin n → DerivLp n ∞ Ω) (f : Fin n → ℕ → DerivLp n 2 Ω)
    (α Λ F0 U0 : ℝ) (hΛ : 0 ≤ Λ) (hF0 : 0 ≤ F0) (hU0 : 0 ≤ U0)
    (hEll : ∀ j,AEUniformlyElliptic (A j) α)
    (hCoeff : ∀ j i k,‖A j i k‖ ≤ Λ) (hForce : ∀ i j,‖f i j‖ ≤ F0)
    (hBase : ∀ i j,‖wkpBaseCoordinateCLM (T i j)‖ ≤ U0)
    (hEquation : ∀ i j,IsInteriorWeakDivergenceSolution (A j) (f i j) (T i j))
    (hStrong : ∀ i,Tendsto (fun j => wkpBaseCoordinateCLM (T i j)) atTop
      (𝓝 (wkpCoordinateCLM (singleDerivIndex n i) U)))
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ)) (hη : tsupport η.toFun ⊆ Ω)
    (hone : ∀ x ∈ N,η.toFun x=1) :
    ∃ V : WkpSpaceOn n 2 2 N,lowerOrderCLM (by omega : 1 ≤ 2) V=restrictCLM hN.measurableSet hsub U := by
  let S (i : Fin n) (j : ℕ) : WkpSpaceOn n 1 2 N := restrictCLM hN.measurableSet hsub (T i j)
  let B := 1+nativeH1CutoffEnergyBudget (Ω := Ω) α Λ F0 U0 η
  have hBound (i : Fin n) (j : ℕ) : ‖S i j‖ ≤ B :=
    (native_H1_inner_norm_le_cutoff_norm_of_one hΩ.isOpen hN hsub η hη hone (T i j)).trans
      (native_H1_cutoff_norm_le_from_actual_weak_equation (A j) (hEll j) (f i j) (T i j)
        (hEquation i j) Λ F0 U0 hΛ hF0 hU0 (hCoeff j) (hForce i j) (hBase i j) η hη)
  have hStrongN (i : Fin n) : Tendsto (fun j => wkpBaseCoordinateCLM (S i j)) atTop
      (𝓝 (wkpCoordinateCLM (singleDerivIndex n i) (restrictCLM hN.measurableSet hsub U))) := by
    have hh := (restrictDerivLp (p := (2 : ENNReal)) hsub).continuous.continuousAt.tendsto.comp (hStrong i)
    change Tendsto (fun j => wkpCoordinateCLM (baseIndex n 1) (restrictCLM hN.measurableSet hsub (T i j))) atTop _
    simpa only [native_restrict_H1_coordinate] using! hh
  exact exists_native_H2_of_bounded_strong_first_field_limits
    (restrictCLM hN.measurableSet hsub U) S B hBound hStrongN


end WeightedCalderon.CriticalRegularity
