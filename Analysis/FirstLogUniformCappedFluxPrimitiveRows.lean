module

public import CappedFluxPrimitiveRows
public import CappedRelativeFluxScale

/-!
# Uniform genuine H1/L-infinity primitive rows for native coefficients

The actual bounded primitive and actual derivative-row primitive agree
as native H1 graphs by base-coordinate uniqueness. Actual L-infinity
classes of Db are constructed from the first-log bound on the actual domain. Native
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

theorem exists_first_log_uniform_actual_capped_native_flux_primitive_rows {n : ℕ}
    (p B J0 J1 : ℝ) (hp : 1 < p) (hJ1 : 0 ≤ J1) :
    ∃ C : ℝ,0 < C ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))},IsOpen Ω → Bornology.IsBounded Ω →
      ∀ (b : EuclideanSpace ℝ (Fin n) → ℝ),
      ContDiff ℝ ∞ b → HasCompactSupport b →
      (∀ x ∈ Ω,|b x| ≤ J0) → (∀ x ∈ Ω,‖gradient b x‖ ≤ J1) →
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
        (∀ k,‖β k‖ ≤ J1) ∧
        (∀ i k,(∑ j : Fin n,A i j • wkpCoordinateCLM (singleDerivIndex n j) (partialDerivCLM k W))=
          wkpCoordinateCLM (singleDerivIndex n k) (H i)-β k • wkpBaseCoordinateCLM (H i)) := by
  obtain ⟨C0,hC0,hFlux⟩ := exists_uniform_normalized_capped_flux_bound
    (E := EuclideanSpace ℝ (Fin n)) p B hp
  let C := Real.exp J0*C0
  have hC : 0 < C := mul_pos (Real.exp_pos _) hC0
  refine ⟨C,hC,?_⟩
  intro Ω hΩ hΩb b hb hbc hb0 hb1 μ ε L hμ hμB hε hL W hg A hA
  obtain ⟨H,hBase,hRows⟩ := exists_actual_capped_normalized_H1_flux_primitive_rows
    hΩ hΩb p μ ε L hp hε (zero_lt_one.trans_le hL) b hb hbc W A hA
  have hdb (k : Fin n) : ContDiff ℝ ∞ (PDE.partialDeriv k b) := by
    simpa only [PDE.iteratedPartialDeriv] using PDE.contDiff_top_iteratedPartialDeriv hb [k]
  have hDbCap (k : Fin n) : ∀ᵐ x ∂domainMeasure n Ω,‖PDE.partialDeriv k b x‖ ≤ J1 := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    rw [←PDE.gradient_apply_eq_partialDeriv]
    exact (PiLp.norm_apply_le (gradient b x) k).trans (hb1 x hx)
  have hPoint (i : Fin n) : ∀ᵐ x ∂domainMeasure n Ω,
      ‖wkpBaseCoordinateCLM (H i) x‖ ≤ C*μ := by
    filter_upwards [hBase i,hg,ae_restrict_mem hΩ.measurableSet] with x hx hgx hxΩ
    rw [hx,norm_mul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    have he : Real.exp (b x) ≤ Real.exp J0 :=
      Real.exp_le_exp.mpr ((le_abs_self _).trans (hb0 x hxΩ))
    have hFluxx := hFlux μ ε L hμ hμB hε hL
      (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) hgx
    have hComp : ‖cappedScaleNormalizedFlux p μ ε L
        (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) i‖ ≤ C0*μ :=
      (PiLp.norm_apply_le _ i).trans hFluxx
    exact (mul_le_mul he hComp (norm_nonneg _) (Real.exp_pos _).le).trans_eq
      (by dsimp only [C];ring)
  have hPmem (i : Fin n) : MemLp (wkpBaseCoordinateCLM (H i)) ∞ (domainMeasure n Ω) :=
    memLp_top_of_bound (Lp.aestronglyMeasurable _) (C*μ) (hPoint i)
  let P := fun i => (hPmem i).toLp _
  have hRep (i : Fin n) : (P i : EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n Ω]
      wkpBaseCoordinateCLM (H i) := (hPmem i).coeFn_toLp
  have hNorm (i : Fin n) : ‖P i‖ ≤ C*μ := by
    apply Lp.norm_top_le_of_ae_bound (mul_nonneg hC.le hμ.le)
    filter_upwards [hRep i,hPoint i] with x hx hpx
    simpa only [hx] using hpx
  have hMem (k : Fin n) : MemLp (PDE.partialDeriv k b) ∞ (domainMeasure n Ω) :=
    memLp_top_of_bound (hdb k).continuous.aestronglyMeasurable J1 (hDbCap k)
  let β (k : Fin n) : DerivLp n ∞ Ω := (hMem k).toLp _
  have hβ (k : Fin n) : (β k : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω]
      PDE.partialDeriv k b := (hMem k).coeFn_toLp
  have hβNorm (k : Fin n) : ‖β k‖ ≤ J1 := by
    apply Lp.norm_top_le_of_ae_bound hJ1
    filter_upwards [hβ k,hDbCap k] with x hx hbx
    simpa only [hx] using hbx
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
