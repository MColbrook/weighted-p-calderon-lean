module

public import CappedFluxPrimitiveRows

/-!
# Uniform genuine H1/L-infinity primitive rows for native coefficients

The actual bounded primitive and actual derivative-row primitive agree
as native H1 graphs by base-coordinate uniqueness. Actual L-infinity
classes of Db are constructed from the compact smooth logarithm. Native
L2 uniqueness then gives the literal coefficient-row identity needed for
H1/H10 integration by parts. All outside norm constants precede the
regularizations, amplitude, domain and native state. This is a true flux
identity, not a singular Caccioppoli or continuity conclusion.
Reuse: pinned native weak-graph uniqueness and actual Lp multiplier
representatives. Assembly: Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open scoped ENNReal InnerProductSpace Sobolev ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

theorem exists_uniform_actual_capped_native_flux_primitive_rows {n : ℕ}
    (p B : ℝ) (hp : 1 < p)
    (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b) :
    ∃ C B1 : ℝ,0 < C ∧ 0 ≤ B1 ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))},IsOpen Ω → Bornology.IsBounded Ω →
      ∀ μ ε L : ℝ,0 < μ → μ ≤ B → 0 < ε → 1 ≤ L →
      ∀ W : WkpSpaceOn n 2 2 Ω,
      (∀ᵐ x ∂domainMeasure n Ω,‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x‖ ≤ μ) →
      ∀ A : Fin n → Fin n → DerivLp n ∞ Ω,
      (∀ i j,(A i j : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω]
        fun x => Real.exp (b x)*jacobianMatrix (cappedScaleNormalizedFlux p μ ε L)
          (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) i j) →
      ∃ (H : Fin n → WkpSpaceOn n 1 2 Ω) (P β : Fin n → DerivLp n ∞ Ω),
        (∀ i,(P i : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω] wkpBaseCoordinateCLM (H i)) ∧
        (∀ i,‖P i‖ ≤ C*μ) ∧
        (∀ k,(β k : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω] PDE.partialDeriv k b) ∧
        (∀ k,‖β k‖ ≤ B1) ∧
        (∀ i k,(∑ j : Fin n,A i j • wkpCoordinateCLM (singleDerivIndex n j) (partialDerivCLM k W))=
          wkpCoordinateCLM (singleDerivIndex n k) (H i)-β k • wkpBaseCoordinateCLM (H i)) := by
  obtain ⟨C,hC,hPrimitive⟩ := exists_uniform_actual_capped_normalized_H1_flux_primitive p B hp b hb hbc
  obtain ⟨B0,B1,hB0,hB1,hbounds⟩ := smooth_compact_scalar_and_gradient_bounds b hb hbc
  have hdb (k : Fin n) : ContDiff ℝ (⊤ : ℕ∞) (PDE.partialDeriv k b) := by
    simpa only [PDE.iteratedPartialDeriv] using PDE.contDiff_top_iteratedPartialDeriv hb [k]
  have hDbCap (k : Fin n) (x : EuclideanSpace ℝ (Fin n)) : ‖PDE.partialDeriv k b x‖ ≤ B1 := by
    rw [← PDE.gradient_apply_eq_partialDeriv]
    exact (PiLp.norm_apply_le (gradient b x) k).trans (hbounds x).2
  refine ⟨C,B1,hC,hB1,?_⟩
  intro Ω hΩ hΩb μ ε L hμ hμB hε hL W hg A hA
  obtain ⟨H,P,hBase,hD,hRep,hNorm⟩ := hPrimitive hΩ hΩb μ ε L hμ hμB hε hL W hg
  obtain ⟨Hrow,hBaseRow,hRows⟩ := exists_actual_capped_normalized_H1_flux_primitive_rows
    hΩ hΩb p μ ε L hp hε (zero_lt_one.trans_le hL) b hb hbc W A hA
  have hSame : Hrow=H := by
    funext i
    exact WkpSpaceOn.ext_of_base_ae hΩ (Hrow i) (H i) ((hBaseRow i).trans (hBase i).symm)
  rw [hSame] at hRows
  have hMem (k : Fin n) : MemLp (PDE.partialDeriv k b) ∞ (domainMeasure n Ω) :=
    memLp_top_of_bound (hdb k).continuous.aestronglyMeasurable B1 (.of_forall (hDbCap k))
  let β (k : Fin n) : DerivLp n ∞ Ω := (hMem k).toLp _
  have hβ (k : Fin n) : (β k : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω]
      PDE.partialDeriv k b := (hMem k).coeFn_toLp
  have hβNorm (k : Fin n) : ‖β k‖ ≤ B1 := by
    apply Lp.norm_top_le_of_ae_bound hB1
    filter_upwards [hβ k] with x hx
    rw [hx]
    exact hDbCap k x
  refine ⟨H,P,β,hRep,hNorm,hβ,hβNorm,?_⟩
  intro i k
  apply Lp.ext
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      (fun j : Fin n => A i j • wkpCoordinateCLM (singleDerivIndex n j) (partialDerivCLM k W)),
    ae_all_iff.mpr (fun j : Fin n => Lp.coeFn_lpSMul (r := (2 : ENNReal)) (A i j)
      (wkpCoordinateCLM (singleDerivIndex n j) (partialDerivCLM k W))),
    hRows i k,Lp.coeFn_sub (wkpCoordinateCLM (singleDerivIndex n k) (H i))
      (β k • wkpBaseCoordinateCLM (H i)),
    Lp.coeFn_lpSMul (r := (2 : ENNReal)) (β k) (wkpBaseCoordinateCLM (H i)),hβ k]
    with x hSum hMul hRow hSub hProd hβx
  simp only [Pi.smul_apply,smul_eq_mul,Pi.mul_apply] at hMul hProd
  simp only [Pi.sub_apply] at hSub
  rw [hSum,hSub,hProd,hβx]
  simpa only [hMul] using hRow


end WeightedCalderon.CriticalRegularity
