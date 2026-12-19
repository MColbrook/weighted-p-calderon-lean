module

public import NativeSingleTestEnergy
public import NativeSuperlevelSobolev
public import PDE.Spaces.Sobolev.GraphSpace.Norms

/-!
# Actual full native H1 cutoff budget from the true scalar weak equation

The actual untruncated squared-cutoff test gives weighted derivative
energy. Genuine coefficient entry caps, source/base L2 norms, the true
cutoff product rule and exact Hilbert graph norm decomposition give a
complete H1 graph bound. All constants are displayed and no gradient,
H1 estimate or smoothness of the unknown is supplied.
Reuse: pinned native elliptic energy and Hilbert graph identities, with
the earlier actual single-test proof by this AI author.
New bound assembly: Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal InnerProductSpace Sobolev Distributions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

theorem native_H1_norm_sq_eq_base_add_gradient {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (U : WkpSpaceOn n 1 2 Ω) :
    ‖U‖^2=‖wkpBaseCoordinateCLM U‖^2+‖wkpGradientCLM U‖^2 := by
  have hGrad : ‖wkpGradientCLM U‖^2=
      ∑ i : Fin n,‖wkpCoordinateCLM (singleDerivIndex n i) U‖^2 := Lp.norm_euclideanTuple_sq _
  rw [hGrad]
  exact ambient_norm_sq_eq_base_sq_add_sum_deriv_sq U.val

def nativeH1CutoffEnergyBudget {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (α Λ F0 U0 : ℝ) (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ)) : ℝ :=
  (‖testFunctionLpTop (Ω := Ω) η‖^2+2*(∑ i : Fin n,‖partialTestFunctionLpTop (Ω := Ω) η i‖^2))*U0^2+
    2*(4*((n : ℝ)*Λ*(∑ i : Fin n,‖partialTestFunctionLpTop (Ω := Ω) η i‖))^2*U0^2+
      2*α*‖testFunctionLpTop (Ω := Ω) η‖^2*F0*U0)/α^2

theorem native_H1_cutoff_norm_le_from_actual_weak_equation {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} [hΩ : SobolevSpace.Boundary.C1ExtensionAtlas n Ω]
    (A : Fin n → Fin n → DerivLp n ∞ Ω) {α : ℝ} (hA : AEUniformlyElliptic A α)
    (f : DerivLp n 2 Ω) (u : WkpSpaceOn n 1 2 Ω) (hu : IsInteriorWeakDivergenceSolution A f u)
    (Λ F0 U0 : ℝ) (hΛ : 0 ≤ Λ) (hF0 : 0 ≤ F0) (hU0 : 0 ≤ U0)
    (hCoeff : ∀ i j,‖A i j‖ ≤ Λ) (hForce : ‖f‖ ≤ F0) (hBase : ‖wkpBaseCoordinateCLM u‖ ≤ U0)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),ℝ)) (hη : tsupport η.toFun ⊆ Ω) :
    ‖(cutoffH1ToH10 hΩ.isOpen η hη u : WkpSpaceOn n 1 2 Ω)‖ ≤
      1+nativeH1CutoffEnergyBudget (Ω := Ω) α Λ F0 U0 η := by
  have hα : 0 < α := hA.1
  let q : DerivLp n ∞ Ω := testFunctionLpTop η
  let d (i : Fin n) : DerivLp n ∞ Ω := partialTestFunctionLpTop η i
  let D := ∑ i : Fin n,‖d i‖
  let S := ∑ i : Fin n,‖d i‖^2
  let J := 4*((n : ℝ)*Λ*D)^2*U0^2+2*α*‖q‖^2*F0*U0
  let v : WkpSpaceOn n 1 2 Ω := cutoffH1ToH10 hΩ.isOpen η hη u
  have hCoeffSum : (∑ i : Fin n,∑ j : Fin n,‖A i j‖*‖d i‖) ≤ (n : ℝ)*Λ*D := by
    apply (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
      mul_le_mul_of_nonneg_right (hCoeff i j) (norm_nonneg _)))).trans_eq
    simp only [Finset.sum_const,Finset.card_fin,nsmul_eq_mul,← Finset.mul_sum]
    dsimp only [D]
    ring
  have hEnergy := native_cutoff_gradient_sq_le_of_single_equation A hA f u η hη
    (hu.equation (cutoffH1ToH10 hΩ.isOpen (squaredCutoff η) ((tsupport_squaredCutoff_subset η).trans hη) u))
  have hCoarse : α^2*(∑ i : Fin n,‖(q • wkpCoordinateCLM (singleDerivIndex n i) u : DerivLp n 2 Ω)‖^2) ≤ J := by
    apply hEnergy.trans
    dsimp only [J]
    gcongr
  have hGrad := native_norm_gradient_cutoff_sq_le η hη u
  have hGradα := mul_le_mul_of_nonneg_left hGrad (sq_nonneg α)
  have hBaseV : ‖wkpBaseCoordinateCLM v‖ ≤ ‖q‖*U0 := by
    change ‖baseCoordCLM (cutoffH1ToH10 hΩ.isOpen η hη u)‖ ≤ _
    rw [baseCoordCLM_cutoffH1ToH10]
    exact (Lp.norm_smul_le (r := (2 : ENNReal)) _ _).trans
      (mul_le_mul_of_nonneg_left hBase (norm_nonneg _))
  have hBaseSq := pow_le_pow_left₀ (norm_nonneg _) hBase 2
  have hBaseVSq := pow_le_pow_left₀ (norm_nonneg _) hBaseV 2
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hTailScaled := mul_le_mul_of_nonneg_left hBaseSq (by positivity : 0 ≤ 2*α^2*S)
  have hGradBudget : α^2*‖wkpGradientCLM v‖^2 ≤ 2*J+2*α^2*S*U0^2 := by
    nlinarith only [hCoarse,hGradα,hTailScaled]
  have hGradBound : ‖wkpGradientCLM v‖^2 ≤ 2*J/α^2+2*S*U0^2 := by
    have hDiv : ‖wkpGradientCLM v‖^2 ≤ (2*J+2*α^2*S*U0^2)/α^2 :=
      (le_div_iff₀ (sq_pos_of_pos hA.1)).mpr (by nlinarith only [hGradBudget])
    calc
      _ ≤ (2*J+2*α^2*S*U0^2)/α^2 := hDiv
      _ = 2*J/α^2+2*S*U0^2 := by field_simp [hA.1.ne'] <;> ring
  have hNorm : ‖v‖^2 ≤ (‖q‖^2+2*S)*U0^2+2*J/α^2 := by
    rw [native_H1_norm_sq_eq_base_add_gradient]
    nlinarith only [hBaseVSq,hGradBound]
  change ‖v‖ ≤ 1+_
  dsimp only [nativeH1CutoffEnergyBudget]
  change ‖v‖ ≤ 1+((‖q‖^2+2*S)*U0^2+2*J/α^2)
  nlinarith only [hNorm,sq_nonneg (‖v‖-1/2)]


end WeightedCalderon.CriticalRegularity
