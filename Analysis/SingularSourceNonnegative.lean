module

public import SingularH10Source
public import SmoothNegativeH10

/-! Positivity of the actual singular constrained finite-energy source
problem. The genuinely constructed smooth negative H10 composition has
zero gradient on the same critical set and finite literal DJ energy;
it is therefore an admissible test in the actual source equation.
The proved weighted-completion/H10 correspondence turns zero energy
into the zero test. No global uniform upper ellipticity or assumed
positivity of the inverse is used. This is the singular counterpart
of the attributed WeakSourceNonnegative maximum-principle proof.
New proof: Codex AI. Reuses Mathlib, PDEAtlas and
the explicitly attributed OpenAI Calderon negative-probe strategy. -/

@[expose] public section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
noncomputable section

namespace WeightedCalderon.SingularSource
open EllipticPdes MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Sobolev Topology

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

 theorem h10SourceSolution_nonnegative
    (D : SmoothBoundedDomain (m+1)) (hp : 1 < p) (hp2 : p < 2)
    (c N : ℝ) (hc : 0 < c) (hN : 0 < N)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (ham : AEStronglyMeasurable a (domainMeasure D.carrier))
    (hγlo : ∀ᵐ x ∂domainMeasure D.carrier, c ≤ γ x)
    (haBound : ∀ᵐ x ∂domainMeasure D.carrier, ‖a x‖ ≤ N)
    (F : Lp ℝ 2 (domainMeasure D.carrier))
    (hF : ∀ᵐ x ∂domainMeasure D.carrier, 0 ≤ F x)
    (U : H¹₀((D.carrier : Set (Space (m+1)))))
    (hU : IsH10SourceSolution D p γ a F U) :
    ∀ᵐ x ∂domainMeasure D.carrier, 0 ≤ wkpBaseCoordinateCLM U.val x := by
  obtain ⟨ψ,hψ,hzero,hnonpos,hneg,hslope,hcompose⟩ :=
    GreenSource.exists_smooth_negative_H10_tests (D.carrier : Set (Space (m+1))) D.carrier.isOpen.measurableSet
  obtain ⟨V,hbase,hgrad⟩ := hcompose U
  let s := fun x => deriv ψ (wkpBaseCoordinateCLM U.val x)
  have hsM : AEStronglyMeasurable (fun x => (s x)^2) (domainMeasure D.carrier) :=
    ((hψ.continuous_deriv (by simp)).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (wkpBaseCoordinateCLM U.val))).pow 2
  have hsbound : ∀ x, ‖(s x)^2‖ ≤ (1 : ℝ) := by
    intro x
    have hs := hslope (wkpBaseCoordinateCLM U.val x)
    dsimp only [s]
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    nlinarith [hs.1,hs.2]
  have hcritV : ∀ᵐ x ∂domainMeasure D.carrier, a x = 0 → wkpGradientCLM V.val x = 0 := by
    filter_upwards [hgrad,hU.1] with x hx hcrit hax
    rw [hx,hcrit hax,smul_zero]
  have hQV : Integrable (fun x => ⟪wkpGradientCLM V.val x,
      fluxDerivative p (γ x) (a x) (wkpGradientCLM V.val x)⟫_ℝ) (domainMeasure D.carrier) := by
    apply (hU.2.1.mul_bdd hsM (Eventually.of_forall hsbound)).congr
    filter_upwards [hgrad] with x hx
    rw [hx,map_smul,real_inner_smul_left,inner_smul_right]
    dsimp only [s]
    ring
  have hnon : ∀ᵐ x ∂domainMeasure D.carrier,
      0 ≤ ⟪wkpGradientCLM U.val x,
        fluxDerivative p (γ x) (a x) (wkpGradientCLM U.val x)⟫_ℝ := by
    filter_upwards [hγlo] with x hx
    rw [← tensorSqrt_norm_sq p (γ x) hp (lt_of_lt_of_le hc hx).le (a x) (wkpGradientCLM U.val x)]
    exact sq_nonneg _
  have hpoint : (fun x => ⟪wkpGradientCLM V.val x,
      fluxDerivative p (γ x) (a x) (wkpGradientCLM V.val x)⟫_ℝ) ≤ᵐ[domainMeasure D.carrier]
      fun x => ⟪wkpGradientCLM U.val x,
        fluxDerivative p (γ x) (a x) (wkpGradientCLM V.val x)⟫_ℝ := by
    filter_upwards [hgrad,hnon] with x hx hpos
    have hs := hslope (wkpBaseCoordinateCLM U.val x)
    have hss : s x * s x ≤ s x := by dsimp only [s];nlinarith [hs.1,hs.2]
    calc
      _ = (s x*s x) * ⟪wkpGradientCLM U.val x,
          fluxDerivative p (γ x) (a x) (wkpGradientCLM U.val x)⟫_ℝ := by
        rw [hx,map_smul,real_inner_smul_left,inner_smul_right]
        dsimp only [s]
        ring
      _ ≤ s x * ⟪wkpGradientCLM U.val x,
          fluxDerivative p (γ x) (a x) (wkpGradientCLM U.val x)⟫_ℝ :=
        mul_le_mul_of_nonneg_right hss hpos
      _ = _ := by rw [hx,map_smul,inner_smul_right]
  have hweak := hU.2.2 V hcritV hQV
  have hload : (∫ x, F x * (wkpCoordinateCLM (baseIndex (m+1) 1) V.val) x
      ∂domainMeasure D.carrier) ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [hF,hbase] with x hx hb
    change F x * wkpBaseCoordinateCLM V.val x ≤ 0
    rw [hb]
    exact mul_nonpos_of_nonneg_of_nonpos hx (hnonpos _)
  have henergy : (∫ x, ⟪wkpGradientCLM V.val x,
      fluxDerivative p (γ x) (a x) (wkpGradientCLM V.val x)⟫_ℝ ∂domainMeasure D.carrier) ≤ 0 :=
    (integral_mono_ae hQV hweak.1 hpoint).trans (hweak.2.trans_le hload)
  obtain ⟨z,hz⟩ := exists_completion_of_finite_energy_H10 D hp hp2 c N hc hN γ a hγm ham hγlo haBound V hcritV hQV
  have hpair := original_tensor_pairing D hp hp2 c N hc hN γ a hγm ham hγlo haBound z z
  rw [hz] at hpair
  have hzz : ⟪z,z⟫_ℝ ≤ 0 := hpair.2.symm.trans_le henergy
  have hz0 : z = 0 := (inner_self_eq_zero (𝕜 := ℝ)).mp (le_antisymm hzz (real_inner_self_nonneg))
  have hV0 : V = 0 := by rw [← hz,hz0,map_zero]
  have hVbase : (wkpBaseCoordinateCLM V.val : Space (m+1) → ℝ)
      =ᵐ[domainMeasure D.carrier] fun _ => 0 := by
    rw [hV0]
    exact Lp.coeFn_zero ℝ 2 (domainMeasure D.carrier)
  filter_upwards [hbase,hVbase] with x hx hz
  by_contra hbad
  have hlt : wkpBaseCoordinateCLM U.val x < 0 := lt_of_not_ge hbad
  have hψzero : ψ (wkpBaseCoordinateCLM U.val x) = 0 := hx.symm.trans hz
  exact (hneg _ hlt).ne hψzero

end WeightedCalderon.SingularSource
end
