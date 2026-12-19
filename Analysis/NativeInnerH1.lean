module

public import NativeAdjointIntegral
public import NativeAdjointRestriction

/-!
# The actual L2 tested solution becomes a genuine inner-domain weak H1 state

The global cutoff H1 graph is constructed by Friedrichs. Where the fixed
cutoff equals one its base is the original L2 solution. Literal adjoint
restriction preserves the original forcing, then actual H10 test density
proves the full native weak equation there. No H1 or weak-equation bridge
for the original unknown is an assumption.
Author: Codex AI; Mathlib/PDEAtlas reuse Apache-2.0.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set
open scoped ENNReal Sobolev InnerProductSpace
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Profile
open SobolevSpace.Extension.Lp

variable {n : ℕ} {Ω N : Set (EuclideanSpace ℝ (Fin n))}

set_option backward.isDefEq.respectTransparency false

theorem exists_inner_H1_fullWeak_of_native_adjoint_L2
    (hΩ : MeasurableSet Ω) (hN : IsOpen N) (hNΩ : N ⊆ Ω)
    (h : ℝ) (hh : 0 < h)
    (F : FullLinearCoefficientIndex n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hF : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (F t))
    (J : FullLinearCoefficientIndex n → List (Fin n) → DerivLp n ∞ univ)
    (hJ : ∀ t β, (J t β : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n univ]
      PDE.iteratedPartialDeriv β (F t))
    (A : Fin n → Fin n → Coefficient n)
    (hA0 : ∀ i j, coefficientBase (A i j) = J (.inr (.inr (i,j))) [])
    (hA1 : ∀ i j, coefficientDerivative (A i j) j = J (.inr (.inr (i,j))) [j])
    {alpha : ℝ} (hEll : AEUniformlyElliptic (fun i j ↦ coefficientBase (A i j)) alpha)
    (u f : DerivLp n 2 Ω)
    (heq : ∀ φ : NativeTest n, tsupport φ.toFun ⊆ Ω →
      ⟪u, nativeFormalAdjointRow h (fun i j ↦ F (.inr (.inr (i,j)))) (fun i j ↦ hF _)
        (fun j ↦ F (.inr (.inl j))) (fun j ↦ hF _)
        (restrictDerivLp (subset_univ Ω) (J (.inl ()) [])) φ⟫_ℝ =
          ⟪f, domainJetRow Ω [] φ⟫_ℝ)
    (χ : NativeTest n) (hχ : tsupport χ.toFun ⊆ Ω) (hχone : ∀ x ∈ N, χ.toFun x = 1) :
    ∃ v : H¹(N), baseRepresentative v =ᵐ[domainMeasure n N] (u : EuclideanSpace ℝ (Fin n) → ℝ) ∧
      IsInteriorWeakFullDivergenceSolution
        (fun i j ↦ h ^ 2 • restrictDerivLp (subset_univ N) (J (.inr (.inr (i,j))) []))
        (nativeDivergenceDrift (Ω := N) h (fun i j ↦ J (.inr (.inr (i,j)))) (fun j ↦ J (.inr (.inl j))))
        (-restrictDerivLp (subset_univ N) (J (.inl ()) [])) (-restrictDerivLp hNΩ f) v := by
  obtain ⟨U, hU⟩ := exists_H1_cutoff_of_native_adjoint_L2 hΩ h hh F hF J hJ A hA0 hA1 hEll u f heq χ hχ
  let v := restrictCLM hN.measurableSet (subset_univ N) U
  have hv := restrictCLM_apply_ae hN.measurableSet (subset_univ N) U (baseIndex n 1)
  change (wkpCoordinateCLM (baseIndex n 1) v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n N]
    (wkpCoordinateCLM (baseIndex n 1) U : EuclideanSpace ℝ (Fin n) → ℝ) at hv
  rw [hU] at hv
  have hχAE := ae_mono (domainMeasure_le (subset_univ N)) (testJetTop_ae (asGlobalTest χ) [])
  have hmul := ae_mono (domainMeasure_le (subset_univ N))
    (Lp.coeFn_lpSMul (r := (2 : ENNReal)) (testJetTop (asGlobalTest χ) []) (zeroExtendLp hΩ u))
  have hzero := ae_mono (domainMeasure_le hNΩ) (zeroExtendLp_agree_ae hΩ u)
  have hmem : ∀ᵐ x ∂domainMeasure n N, x ∈ N := ae_restrict_mem hN.measurableSet
  have hbase : baseRepresentative v =ᵐ[domainMeasure n N] (u : EuclideanSpace ℝ (Fin n) → ℝ) := by
    apply hv.trans
    filter_upwards [hχAE, hmul, hzero, hmem] with x hx hm hz hin
    rw [hm]
    change testJetTop (asGlobalTest χ) [] x * zeroExtendLp hΩ u x = u x
    rw [hx]
    change χ.toFun x * zeroExtendLp hΩ u x = u x
    rw [hχone x hin, hz, one_mul]
  have hbaseEq : wkpBaseCoordinateCLM v = restrictDerivLp hNΩ u :=
    Lp.ext (hbase.trans (restrictDerivLp_apply_ae hNΩ u).symm)
  refine ⟨v, hbase, ?_⟩
  apply fullWeak_of_nativeFormalAdjoint hN h v
    (fun i j ↦ F (.inr (.inr (i,j)))) (fun i j ↦ hF _)
    (fun i j ↦ J (.inr (.inr (i,j)))) (fun i j ↦ hJ _)
    (fun j ↦ F (.inr (.inl j))) (fun j ↦ hF _)
    (fun j ↦ J (.inr (.inl j))) (fun j ↦ hJ _)
  intro φ hφ
  rw [hbaseEq]
  have ht := heq φ (hφ.trans hNΩ)
  rw [inner_nativeFormalAdjointRow_restrict hΩ hN.measurableSet hNΩ h F hF J hJ u φ hφ,
    inner_domainJetRow_restrict hN.measurableSet hNΩ f [] φ hφ] at ht
  exact ht

end WeightedCalderon.Friedrichs
