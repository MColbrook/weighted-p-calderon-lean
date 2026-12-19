module

public import CappedH1FluxForcing
public import PDE.Spaces.Sobolev.Approximation.Density.Global
public import PDE.Spaces.Sobolev.GraphSpace.Local.Restriction

/-!
# Actual weak derivative of the logarithmic capped forcing

The forcing is not supplied with a differentiated equation. Its genuine H1
representative is constructed by the bounded-flux chain rule and the smooth
Leibniz rule; weak-derivative uniqueness identifies every other H1
representative with it. The displayed derivative retains both the drift
term containing D A(Du) D(partial_k u) and the true second derivatives of b.
Reuse: PDEAtlas Team's compact smooth multiplier and Banach chain rule,
Apache-2.0, commit 5667695a5658fd715b2b0066e961f33fe056b258.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem compactScalarSobolevMultiplier_first_ae {n : ℕ}
    (O : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n) → ℝ)
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hac : HasCompactSupport a)
    (U : WkpSpaceOn n 1 2 O) (k : Fin n) :
    (wkpCoordinateCLM (singleDerivIndex n k)
      (WeakProblem.compactScalarSobolevMultiplier O (2 : ENNReal) a ha hac U) :
        EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n O]
      fun x => PDE.partialDeriv k a x * wkpBaseCoordinateCLM U x +
        a x * wkpCoordinateCLM (singleDerivIndex n k) U x := by
  have h := SobolevSpace.VectorValued.compactSmoothMultiplierCLM_derivative_ae
    a ha hac ((SobolevSpace.VectorValued.scalarEquiv (n := n) (k := 1) (p := 2) (Ω := O)).symm U)
    [k] (by simp)
  have hh : (((SobolevSpace.VectorValued.compactSmoothMultiplierCLM
      a ha hac ((SobolevSpace.VectorValued.scalarEquiv (n := n) (k := 1) (p := 2) (Ω := O)).symm U)).val
        (singleDerivIndex n k)) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n O]
      SobolevSpace.VectorValued.smoothLeibnizRepresentative a
        ((SobolevSpace.VectorValued.scalarEquiv (n := n) (k := 1) (p := 2) (Ω := O)).symm U) [k] := by
    simpa only [derivIndexOfList_singleton, firstDerivIndex_one] using h
  filter_upwards [hh] with x hx
  change ((SobolevSpace.VectorValued.compactSmoothMultiplierCLM a ha hac
    ((SobolevSpace.VectorValued.scalarEquiv (n := n) (k := 1) (p := 2) (Ω := O)).symm U)).val
      (singleDerivIndex n k)) x = _
  simpa [SobolevSpace.VectorValued.smoothLeibnizRepresentative,
    SobolevSpace.VectorValued.wordRepresentative, derivativeSplits,
    PDE.iteratedPartialDeriv, derivIndexOfList_singleton, firstDerivIndex_one,
    wkpCoordinateCLM_apply, wkpBaseCoordinateCLM_apply, add_comm] using! hx

theorem capped_log_forcing_derivative_ae {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (p ε L : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L)
    (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b)
    (W : WkpSpaceOn n 2 2 Ω) (F : WkpSpaceOn n 1 2 Ω)
    (hF : (wkpBaseCoordinateCLM F : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω]
      fun x => ⟪cappedRegularizedFlux p 1 ε L
        (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x), gradient b x⟫_ℝ)
    (k : Fin n) :
    (wkpCoordinateCLM (singleDerivIndex n k) F : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n Ω] fun x =>
        ∑ i : Fin n, (
          PDE.partialDeriv k (PDE.partialDeriv i b) x *
            cappedRegularizedFlux p 1 ε L
              (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) i +
          PDE.partialDeriv i b x *
            fderiv ℝ (cappedRegularizedFlux p 1 ε L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
              (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
              (wkpGradientCLM (partialDerivCLM k W) x) i) := by
  classical
  obtain ⟨Q, _, hQ, hDQ, _⟩ := exists_capped_H1_flux_and_log_forcing
    hΩ hΩb p ε L hp hε hL b hb hbc W
  let O : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := ⟨Ω, hΩ⟩
  have hdb (i : Fin n) : ContDiff ℝ (⊤ : ℕ∞) (PDE.partialDeriv i b) := by
    simpa only [PDE.iteratedPartialDeriv] using PDE.contDiff_top_iteratedPartialDeriv hb [i]
  let T (i : Fin n) : WkpSpaceOn n 1 2 Ω :=
    WeakProblem.compactScalarSobolevMultiplier O (2 : ENNReal)
      (PDE.partialDeriv i b) (hdb i) (hbc.partialDeriv i) (Q i)
  let G : WkpSpaceOn n 1 2 Ω := ∑ i, T i
  have hbaseG : (wkpBaseCoordinateCLM G : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n Ω] fun x => ⟪cappedRegularizedFlux p 1 ε L
        (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x), gradient b x⟫_ℝ := by
    have hT := ae_all_iff.mpr fun i : Fin n =>
      WeakProblem.compactScalarSobolevMultiplier_base_ae O (2 : ENNReal)
        (PDE.partialDeriv i b) (hdb i) (hbc.partialDeriv i) (Q i)
    have hsum : wkpBaseCoordinateCLM G = ∑ i, wkpBaseCoordinateCLM (T i) := by
      simp only [G, map_sum]
    rw [hsum]
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => wkpBaseCoordinateCLM (T i)),
      hT, hQ] with x hx hTx hQx
    rw [hx]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    apply Finset.sum_congr rfl
    intro i _
    rw [show wkpBaseCoordinateCLM (T i) x =
      PDE.partialDeriv i b x * wkpBaseCoordinateCLM (Q i) x from hTx i,
      hQx i, PDE.gradient_apply_eq_partialDeriv]
  have hFG : F = G := WkpSpaceOn.ext_of_base_ae hΩ F G (hF.trans hbaseG.symm)
  rw [hFG]
  have hsum : wkpCoordinateCLM (singleDerivIndex n k) G =
      ∑ i, wkpCoordinateCLM (singleDerivIndex n k) (T i) := by simp only [G, map_sum]
  rw [hsum]
  have hT := ae_all_iff.mpr fun i : Fin n =>
    compactScalarSobolevMultiplier_first_ae O (PDE.partialDeriv i b)
      (hdb i) (hbc.partialDeriv i) (Q i) k
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
    (fun i => wkpCoordinateCLM (singleDerivIndex n k) (T i)), hT, hQ, hDQ]
    with x hx hTx hQx hDQx
  rw [hx]
  apply Finset.sum_congr rfl
  intro i _
  refine (hTx i).trans ?_
  exact congrArg₂ (fun a c : ℝ => PDE.partialDeriv k (PDE.partialDeriv i b) x * a +
    PDE.partialDeriv i b x * c) (hQx i) (hDQx i k)


end WeightedCalderon.CriticalRegularity
