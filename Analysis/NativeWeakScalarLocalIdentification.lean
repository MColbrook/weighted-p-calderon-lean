module
public import NativeWeakGradientIdentification
public import PDE.Spaces.Sobolev.GraphSpace.Operators.Restriction

/-! Genuine weak scalar-coordinate identification, including a measurable
subdomain. This adapts the attributed native weak-gradient identification:
actual higher-Lq control and AE convergence imply strong L1 convergence;
continuous exponent restriction and real dual separation identify the SAME
weak scalar graph. Restriction is the proved PDEAtlas native graph CLM.
No scalar-limit/weak-solution identification is assumed.
Codex AI; Mathlib/PDEAtlas and Analytic AI reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev Topology
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

theorem native_weak_scalar_eq_ae_limit {n : ℕ} {q : ENNReal} [Fact (1 ≤ q)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure (domainMeasure n Ω)]
    (hq : 1 < q) (hqtop : q ≠ ∞)
    (V : ℕ → WkpSpaceOn n 1 q Ω) (W : WkpSpaceOn n 1 q Ω)
    (F : Ultrafilter ℕ) (hF : (F : Filter ℕ) ≤ atTop)
    (hweak : ∀ ell : StrongDual ℝ (WkpSpaceOn n 1 q Ω),
      Tendsto (fun j => ell (V j)) (F : Filter ℕ) (𝓝 (ell W)))
    (B : ℝ) (hB : 0 ≤ B) (hbound : ∀ j, ‖V j‖ ≤ B)
    (a : EuclideanSpace ℝ (Fin n) → ℝ)
    (halim : ∀ᵐ x ∂domainMeasure n Ω,
      Tendsto (fun j => wkpBaseCoordinateCLM (V j) x) atTop (𝓝 (a x))) :
    (wkpBaseCoordinateCLM W : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n Ω] a := by
  let C := ‖wkpBaseCoordinateCLM (n := n) (m := 1) (p := q) (Ω := Ω)‖ * B
  have hOp := ContinuousLinearMap.opNorm_nonneg
    (wkpBaseCoordinateCLM (n := n) (m := 1) (p := q) (Ω := Ω))
  have hC : 0 ≤ C := mul_nonneg hOp hB
  have hbaseBound j :
      eLpNorm (fun x => wkpBaseCoordinateCLM (V j) x) q (domainMeasure n Ω)
        ≤ Real.toNNReal C := by
    change eLpNorm (fun x => wkpBaseCoordinateCLM (V j) x) q (domainMeasure n Ω)
      ≤ ENNReal.ofReal C
    apply (ENNReal.le_ofReal_iff_toReal_le
      (Lp.eLpNorm_ne_top (wkpBaseCoordinateCLM (V j))) hC).2
    exact ((wkpBaseCoordinateCLM (n := n) (m := 1) (p := q) (Ω := Ω)).le_opNorm (V j)).trans
      (mul_le_mul_of_nonneg_left (hbound j) hOp)
  obtain ⟨ha1,hL1⟩ := memLp_one_and_tendsto_L1_of_uniform_higher_Lp_bound_ae
    (domainMeasure n Ω) hq hqtop (fun j x => wkpBaseCoordinateCLM (V j) x) a
    (fun j => (Lp.memLp (wkpBaseCoordinateCLM (V j))).aestronglyMeasurable)
    (Real.toNNReal C) hbaseBound halim
  let A : Lp ℝ 1 (domainMeasure n Ω) := ha1.toLp a
  let J : WkpSpaceOn n 1 q Ω →L[ℝ] Lp ℝ 1 (domainMeasure n Ω) :=
    (wkpBaseCoordinateCLM (p := (1 : ENNReal))).comp
      (lowerExponentOfFiniteMeasureCLM hq.le)
  have hJae (Y : WkpSpaceOn n 1 q Ω) :
      (J Y : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[domainMeasure n Ω] fun x => wkpBaseCoordinateCLM Y x :=
    lowerExponentOfFiniteMeasure_apply_ae hq.le Y (baseIndex n 1)
  have hJlim : Tendsto (fun j => J (V j)) atTop (𝓝 A) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm (fun j => J (V j)) a ha1).2
    convert! hL1 using 1
    funext j
    apply eLpNorm_congr_ae
    filter_upwards [hJae (V j)] with x hx
    exact congrArg (fun y => y-a x) hx
  have heq : J W = A := by
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2
    intro ell
    have hw := hweak (ell.comp J)
    have hs := ell.continuous.continuousAt.tendsto.comp (hJlim.mono_left hF)
    exact tendsto_nhds_unique hw hs
  have hWa := hJae W
  rw [heq] at hWa
  exact hWa.symm.trans ha1.coeFn_toLp

theorem native_weak_scalar_eq_ae_limit_on_subdomain {n : ℕ} {q : ENNReal}
    [Fact (1 ≤ q)] {Ω S : Set (EuclideanSpace ℝ (Fin n))}
    [IsFiniteMeasure (domainMeasure n S)]
    (hS : MeasurableSet S) (hSΩ : S ⊆ Ω) (hq : 1 < q) (hqtop : q ≠ ∞)
    (V : ℕ → WkpSpaceOn n 1 q Ω) (W : WkpSpaceOn n 1 q Ω)
    (F : Ultrafilter ℕ) (hF : (F : Filter ℕ) ≤ atTop)
    (hweak : ∀ ell : StrongDual ℝ (WkpSpaceOn n 1 q Ω),
      Tendsto (fun j => ell (V j)) (F : Filter ℕ) (𝓝 (ell W)))
    (B : ℝ) (hB : 0 ≤ B) (hbound : ∀ j, ‖V j‖ ≤ B)
    (a : EuclideanSpace ℝ (Fin n) → ℝ)
    (halim : ∀ᵐ x ∂domainMeasure n S,
      Tendsto (fun j => wkpBaseCoordinateCLM (V j) x) atTop (𝓝 (a x))) :
    (wkpBaseCoordinateCLM W : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n S] a := by
  let T : WkpSpaceOn n 1 q Ω →L[ℝ] WkpSpaceOn n 1 q S :=
    restrictCLM hS hSΩ
  have hTae (Y : WkpSpaceOn n 1 q Ω) :
      (wkpBaseCoordinateCLM (T Y) : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[domainMeasure n S] fun x => wkpBaseCoordinateCLM Y x :=
    restrictCLM_apply_ae hS hSΩ Y (baseIndex n 1)
  have hTlim : ∀ᵐ x ∂domainMeasure n S,
      Tendsto (fun j => wkpBaseCoordinateCLM (T (V j)) x) atTop (𝓝 (a x)) := by
    filter_upwards [ae_all_iff.mpr (fun j => hTae (V j)),halim] with x hx hlx
    simpa only [hx] using! hlx
  have hTweak (ell : StrongDual ℝ (WkpSpaceOn n 1 q S)) :
      Tendsto (fun j => ell (T (V j))) (F : Filter ℕ) (𝓝 (ell (T W))) :=
    hweak (ell.comp T)
  have hTbound j : ‖T (V j)‖ ≤ B :=
    (norm_restrictCLM_apply_le hS hSΩ (V j)).trans (hbound j)
  exact (hTae W).symm.trans
    (native_weak_scalar_eq_ae_limit hq hqtop (fun j => T (V j)) (T W)
      F hF hTweak B hB hTbound a hTlim)

end WeightedCalderon.CriticalRegularity
