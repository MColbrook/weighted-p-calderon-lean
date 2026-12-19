module

public import NativeUpperBallGradient
public import PDE.Elliptic.Regularity.Interior.DeGiorgi.StripEnergy

/-!
# Actual inhomogeneous upper-level strip measure estimate

The true native level-separation theorem is combined with the actual
changed-coefficient upper-level gradient estimate. The scalar load is
retained and explicitly assumed no larger than the current height
1-k; this is imposed at finitely many levels by choosing one real load
threshold later. A true lower-set measure at a fixed lower level forces
the squared upper-level measure to be controlled by the actual strip
measure. No homogeneous PDE or supplied strip estimate is used.
Adapted with attribution from PDEAtlas Team, Apache2.0, immutable commit
5667695a5658fd715b2b0066e961f33fe056b258, DeGiorgi.StripMeasure.
Author of the inhomogeneous changed-coefficient proof: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev Distributions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

theorem exists_actual_upper_level_strip_measure_bound {n : ℕ} [Fact (0 < n)]
    {α Λ m : ℝ} (hα : 0 < α) (hΛ : 0 ≤ Λ) (hm : 0 < m) :
    ∃ C : ℝ, 0 < C ∧
      ∀ A D : Fin n → Fin n → DerivLp n ∞ (ball (0 : EuclideanSpace ℝ (Fin n)) 2),
      (∀ i j, ‖D i j‖ ≤ Λ) → AEUniformlyElliptic D α →
      ∀ (f : DerivLp n 2 (ball (0 : EuclideanSpace ℝ (Fin n)) 2))
        (u : WkpSpaceOn n 1 2 (ball (0 : EuclideanSpace ℝ (Fin n)) 2)),
      IsInteriorWeakDivergenceSolution A f u →
      ∀ M : ℝ, 0 ≤ M → (∀ᵐ x ∂domainMeasure n (ball (0 : EuclideanSpace ℝ (Fin n)) 2), ‖f x‖ ≤ M) →
      (∀ᵐ x ∂domainMeasure n (ball (0 : EuclideanSpace ℝ (Fin n)) 2), wkpBaseCoordinateCLM u x ≤ 1) →
      ∀ k0 : ℝ, 0 ≤ k0 →
      m ≤ (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).real {x | wkpBaseCoordinateCLM u x ≤ k0} →
      ∀ k : ℝ, k0 ≤ k → k < 1 → M ≤ 1-k →
      (∀ i j, ∀ᵐ x ∂domainMeasure n (ball (0 : EuclideanSpace ℝ (Fin n)) 2),
        k < wkpBaseCoordinateCLM u x → A i j x=D i j x) →
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).real
        {x | (1+k)/2 ≤ wkpBaseCoordinateCLM u x}^2 ≤
      C*(volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).real
        {x | k < wkpBaseCoordinateCLM u x ∧ wkpBaseCoordinateCLM u x < (1+k)/2} := by
  let Euc := EuclideanSpace ℝ (Fin n)
  letI : SobolevSpace.Boundary.C1ExtensionAtlas n (ball (0 : Euc) 1) :=
    Classical.choice (SobolevSpace.Boundary.nonempty_c1ExtensionAtlas_ball (0 : Euc) zero_lt_one)
  obtain ⟨P,hP,hsep⟩ := exists_level_separation_sq_le_strip_energy
    ((convex_ball (0 : Euc) 1).isConnected (nonempty_ball.mpr zero_lt_one))
  obtain ⟨G,hG,hgrad⟩ := exists_actual_upper_level_ball_gradient_energy (n := n) hα hΛ
  let μ := volume.restrict (ball (0 : Euc) 1)
  let ν := volume.restrict (ball (0 : Euc) 2)
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  refine ⟨8*P*G*ν.real univ/m^2+1,by positivity,?_⟩
  intro A D hDnorm hDell f u hu M hM hf hupper k0 hk0 hlower k hk hk1 hMheight hmatch
  have h12 : ball (0 : Euc) 1 ⊆ ball 0 2 := ball_subset_ball (by norm_num)
  let U : WkpSpaceOn n 1 2 (ball (0 : Euc) 1) := restrictCLM isOpen_ball.measurableSet h12 u
  have hbase : (wkpBaseCoordinateCLM U : Euc → ℝ) =ᵐ[μ] wkpBaseCoordinateCLM u :=
    restrictCLM_apply_ae isOpen_ball.measurableSet h12 u (baseIndex n 1)
  let b := (1+k)/2
  let E := {x | k < wkpBaseCoordinateCLM u x ∧ wkpBaseCoordinateCLM u x < b}
  have hsets : {x | k < wkpBaseCoordinateCLM U x ∧ wkpBaseCoordinateCLM U x < b} =ᵐ[μ] E :=
    hbase.preimage {t : ℝ | k < t ∧ t < b}
  have henergy (i : Fin n) :
      (∫ x in {x | k < wkpBaseCoordinateCLM U x ∧ wkpBaseCoordinateCLM U x < b},
        (wkpCoordinateCLM (singleDerivIndex n i) U x)^2 ∂μ) =
      ∫ x in E,(wkpCoordinateCLM (singleDerivIndex n i) u x)^2 ∂μ :=
    (setIntegral_congr_set hsets).trans (integral_congr_ae
      (((restrictCLM_apply_ae isOpen_ball.measurableSet h12 u (singleDerivIndex n i)).filter_mono
        (ae_mono Measure.restrict_le_self)).fun_comp (fun t : ℝ => t^2)))
  have hs := hsep U k b (by dsimp only [b]; linarith)
  change (b-k)^2*μ.real _^2*μ.real _^2 ≤
    P*(∑ i,∫ x in _,(wkpCoordinateCLM (singleDerivIndex n i) U x)^2 ∂μ)*μ.real _ at hs
  have hlevel (p : ℝ → Prop) : μ.real {x | p (wkpBaseCoordinateCLM U x)} =
      μ.real {x | p (wkpBaseCoordinateCLM u x)} := measureReal_congr (hbase.preimage {t | p t})
  rw [hlevel (· ≤ k),hlevel (b ≤ ·),measureReal_congr hsets] at hs
  have hsumEnergy :
      (∑ i : Fin n,∫ x in {x | k < wkpBaseCoordinateCLM U x ∧ wkpBaseCoordinateCLM U x < b},
        (wkpCoordinateCLM (singleDerivIndex n i) U x)^2 ∂μ) =
      ∑ i : Fin n,∫ x in E,(wkpCoordinateCLM (singleDerivIndex n i) u x)^2 ∂μ :=
    Finset.sum_congr rfl (fun i _ => henergy i)
  have hs' : (b-k)^2*μ.real {x | wkpBaseCoordinateCLM u x ≤ k}^2*
      μ.real {x | b ≤ wkpBaseCoordinateCLM u x}^2 ≤
      P*(∑ i : Fin n,∫ x in E,(wkpCoordinateCLM (singleDerivIndex n i) u x)^2 ∂μ)*μ.real E :=
    hs.trans_eq (congrArg (fun t : ℝ => P*t*μ.real E) hsumEnergy)
  have hg := hgrad A D hDnorm hDell f u hu M hM hf hupper k (hk0.trans hk) hk1 hmatch
  have hheight : (1-k)^2+M*(1-k) ≤ 2*(1-k)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hMheight (sub_nonneg.mpr hk1.le)]
  have hGHeight : G*((1-k)^2+M*(1-k))*ν.real univ ≤ G*(2*(1-k)^2)*ν.real univ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hheight hG.le) measureReal_nonneg
  have hstripEnergy : (∑ i : Fin n,∫ x in E,(wkpCoordinateCLM (singleDerivIndex n i) u x)^2 ∂μ) ≤
      2*G*((1-k)^2*ν.real univ) := by
    refine (Finset.sum_le_sum (fun i _ => ?_)).trans ((hg.trans hGHeight).trans_eq (by ring))
    rw [inter_comm,← Measure.restrict_restrict
      (measurableSet_lt measurable_const (Lp.stronglyMeasurable _).measurable)]
    exact setIntegral_mono_set
      ((Lp.memLp _).mono_measure (domainMeasure_le h12)).integrable_sq.integrableOn
      (.of_forall fun _ => sq_nonneg _) (.of_forall fun _ hx => hx.1)
  have hstart : (b-k)^2*m^2*μ.real {x | b ≤ wkpBaseCoordinateCLM u x}^2 ≤
      P*(2*G*((1-k)^2*ν.real univ))*μ.real E := by
    calc
      _ ≤ (b-k)^2*μ.real {x | wkpBaseCoordinateCLM u x ≤ k}^2*μ.real {x | b ≤ wkpBaseCoordinateCLM u x}^2 := by
        gcongr
        exact hlower.trans (measureReal_mono (fun _ hx => hx.trans hk))
      _ ≤ _ := hs'.trans (by gcongr)
  have hbound : μ.real {x | b ≤ wkpBaseCoordinateCLM u x}^2 ≤
      (8*P*G*ν.real univ/m^2)*μ.real E := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    refine le_of_mul_le_mul_left ?_ (pow_pos (sub_pos.mpr hk1) 2)
    dsimp only [b] at hstart
    nlinarith only [hstart]
  exact hbound.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) measureReal_nonneg)


end WeightedCalderon.CriticalRegularity
