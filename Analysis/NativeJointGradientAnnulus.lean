module

public import CompactChartGradientUpper
public import NativeReferenceUniformUpper

/-! Genuine compact forward/inverse chart bounds choose COMMON physical
annulus constants before every native graph, amplitude and region.
Actual unknown physical and reference native lower floors, true component
caps and the proved reference upper bound are combined at mu=D*amp.
These functional inputs will be discharged by the source alternatives.
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_native_joint_gradient_annulus_constants {m : ℕ}
    [Fact (0 < m+1)]
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1))) (EuclideanSpace ℝ (Fin (m+1))))
    (hE : ContDiff ℝ 1 (fun x => E x)) (hEi : ContDiff ℝ 1 (fun y => E.symm y))
    (K : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K) (hKt : K ⊆ E.target)
    (κPhys κRef : ℝ) (hκPhys : 0 < κPhys) (hκRef : 0 < κRef) :
    ∃ Dscale θBand : ℝ, 1 ≤ Dscale ∧ 0 < θBand ∧ θBand ≤ 1 ∧
      ∀ (D : Opens (EuclideanSpace ℝ (Fin (m+1))))
        (W H : WkpSpaceOn (m+1) 2 2 D)
        (O : Set (EuclideanSpace ℝ (Fin (m+1)))) (amp : ℝ),
      O ⊆ K → 0 < amp →
      let Z := nativeH1GradientField D (W+H)
      let Zref := nativeH1NormalReferenceField D W H (Fin.last m)
      (∀ᵐ x ∂domainMeasure (m+1) D, x ∈ O →
        κPhys*amp ≤ ‖chartGradientMap E x (Z.val (baseIndex (m+1) 1) x)‖) →
      (∀ᵐ x ∂domainMeasure (m+1) D, x ∈ O →
        κRef*amp ≤ ‖Zref.val (baseIndex (m+1) 1) x‖) →
      (∀ i, ∀ᵐ x ∂domainMeasure (m+1) D, x ∈ O →
        |wkpBaseCoordinateCLM (partialDerivCLM i (W+H)) x| ≤ amp) →
      (∀ᵐ x ∂domainMeasure (m+1) D, x ∈ O →
        ‖Zref.val (baseIndex (m+1) 1) x‖ ≤ (2*Real.sqrt ((m+1 : ℕ) : ℝ))*amp) →
      ∀ᵐ x ∂domainMeasure (m+1) D, x ∈ O →
        θBand*(Dscale*amp) ≤ ‖chartGradientMap E x (Z.val (baseIndex (m+1) 1) x)‖ ∧
        ‖chartGradientMap E x (Z.val (baseIndex (m+1) 1) x)‖ ≤ Dscale*amp ∧
        θBand*(Dscale*amp) ≤ ‖chartGradientMap E x (Zref.val (baseIndex (m+1) 1) x)‖ ∧
        ‖chartGradientMap E x (Zref.val (baseIndex (m+1) 1) x)‖ ≤ Dscale*amp := by
  obtain ⟨Bup,hBup,hUpper⟩ := exists_actual_compact_chart_gradient_upper_bound E hE hEi K hK
  obtain ⟨Binv,hBinv,hInverse⟩ := exists_actual_compact_chart_gradient_range E hE hEi K hK hKt
  let s : ℝ := Real.sqrt ((m+1 : ℕ) : ℝ)
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hBup0 : 0 ≤ Bup := le_trans zero_le_one hBup
  let Dscale : ℝ := max (2*Bup*s) 1
  have hD1 : 1 ≤ Dscale := le_max_right _ _
  have hD : 0 < Dscale := zero_lt_one.trans_le hD1
  let θBand : ℝ := min ((min κPhys (κRef/Binv))/Dscale) 1
  have hθ : 0 < θBand := lt_min (by dsimp only [Dscale]; positivity) zero_lt_one
  have hθD : θBand*Dscale ≤ min κPhys (κRef/Binv) :=
    (le_div_iff₀ hD).mp (min_le_left _ _)
  have hUpperCoeff : Bup*s ≤ Dscale := by
    have hh := le_max_left (2*Bup*s) 1
    have hz := mul_nonneg hBup0 hs.le
    nlinarith
  refine ⟨Dscale,θBand,hD1,hθ,min_le_right _ _,?_⟩
  intro D W H O amp hOK hamp Z Zref hPhys hRef hCaps hRefUpper
  filter_upwards [hPhys,hRef,ae_all_iff.mpr hCaps,hRefUpper,
    ae_all_iff.mpr (nativeH1GradientField_component_ae D (W+H))] with x hp hr hc hru hf hx
  have hxK := hOK hx
  have hPnorm : ‖Z.val (baseIndex (m+1) 1) x‖ ≤ s*amp := by
    apply euclidean_norm_le_sqrt_card_of_component_bound _ amp hamp.le
    intro i
    rw [hf i]
    exact hc i hx
  have hRefPhysical : (κRef/Binv)*amp ≤
      ‖chartGradientMap E x (Zref.val (baseIndex (m+1) 1) x)‖ := by
    have hh := (hr hx).trans (hInverse x hxK _)
    rw [show (κRef/Binv)*amp = (κRef*amp)/Binv by ring]
    exact (div_le_iff₀ hBinv).mpr (by nlinarith)
  refine ⟨?_,?_,?_,?_⟩
  · calc
      θBand*(Dscale*amp) = (θBand*Dscale)*amp := by ring
      _ ≤ κPhys*amp := mul_le_mul_of_nonneg_right (hθD.trans (min_le_left _ _)) hamp.le
      _ ≤ _ := hp hx
  · calc
      _ ≤ Bup*‖Z.val (baseIndex (m+1) 1) x‖ := hUpper x hxK _
      _ ≤ Bup*(s*amp) := mul_le_mul_of_nonneg_left hPnorm hBup0
      _ ≤ Dscale*amp := by nlinarith only [mul_le_mul_of_nonneg_right hUpperCoeff hamp.le]
  · calc
      θBand*(Dscale*amp) = (θBand*Dscale)*amp := by ring
      _ ≤ (κRef/Binv)*amp := mul_le_mul_of_nonneg_right (hθD.trans (min_le_right _ _)) hamp.le
      _ ≤ _ := hRefPhysical
  · calc
      _ ≤ Bup*‖Zref.val (baseIndex (m+1) 1) x‖ := hUpper x hxK _
      _ ≤ Bup*((2*s)*amp) := mul_le_mul_of_nonneg_left (hru hx) hBup0
      _ = (2*Bup*s)*amp := by ring
      _ ≤ Dscale*amp := mul_le_mul_of_nonneg_right (le_max_left _ _) hamp.le

end WeightedCalderon.CriticalRegularity
