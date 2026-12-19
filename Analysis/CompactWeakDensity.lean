module

public import TraceToGraph
public import ClassicalFluxEquation
public import Mathlib.MeasureTheory.Function.Holder

/-!
# The actual compact-test flux equation holds for every W_0^{1,p} test

The zero-trace definition supplies its genuine smooth gradient approximation.
Actual Lp convergence and the continuous Holder inner-product pairing extend
the compact equation. Both integrability and the full variational equation
are proved. Reuse: Mathlib Holder CLMs (Jireh Loreaux, Apache-2.0) and the
existing attributed graph/representative approximation bridges.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set Filter
open WeightedCalderon.WeakProblem WeightedCalderon.CompactTest
open scoped ENNReal ContDiff Distributions InnerProductSpace Topology

variable {n : ℕ} [NeZero n] {Ω : TopologicalSpace.Opens (Space n)}

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 2500000 in
theorem inner_integral_zero_of_compact_tests
    (p : ℝ) (hp : 1 < p) (F : Space n → Space n)
    (hF : MemLp F (GraphDistribution.dualExponent (ENNReal.ofReal p)) (domainMeasure Ω))
    (hzero : ∀ φ : SmoothTest Ω,
      (∫ x : Space n, ⟪F x, gradient (φ : Space n → ℝ) x⟫_ℝ) = 0)
    (v : Space n → ℝ) (g : Space n → Space n)
    (hmem : MemW1p Ω p v g) (htrace : HasZeroTrace Ω p v g) :
    Integrable (fun x => ⟪F x, g x⟫_ℝ) (domainMeasure Ω) ∧
      (∫ x, ⟪F x, g x⟫_ℝ ∂domainMeasure Ω) = 0 := by
  let P := ENNReal.ofReal p
  let Q := GraphDistribution.dualExponent P
  let ν := domainMeasure Ω
  have hP : 1 ≤ P := by
    dsimp only [P]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp.le
  letI : Fact (1 ≤ P) := ⟨hP⟩
  letI : ENNReal.HolderConjugate P Q := GraphDistribution.holder_dualExponent hP
  letI : Fact (1 ≤ Q) := ⟨ENNReal.HolderConjugate.one_le Q P⟩
  obtain ⟨φ, hφv, hφg⟩ := htrace
  let ψ : ℕ → EllipticPdes.testFunctionsNormed (Ω : Set (Space n)) :=
    fun j => ⟨φ j, (φ j).contDiff, (φ j).hasCompactSupport, (φ j).tsupport_subset⟩
  have hgradφ (j : ℕ) : MemLp (gradient (φ j : Space n → ℝ)) P ν :=
    (Lp.memLp _).ae_eq (coeFn_fullVectorGradient_testGraph (p := p) (ψ j))
  let Z : ℕ → Lp (Space n) P ν := fun j => (hgradφ j).toLp (gradient (φ j : Space n → ℝ))
  let G : Lp (Space n) P ν := hmem.gradient_memLp.toLp g
  have hZae (j : ℕ) : (Z j : Space n → Space n) =ᵐ[ν] gradient (φ j : Space n → ℝ) :=
    (hgradφ j).coeFn_toLp
  have hGae : (G : Space n → Space n) =ᵐ[ν] g := hmem.gradient_memLp.coeFn_toLp
  have hnorm (j : ℕ) : eLpNorm (fun x => Z j x - G x) P ν =
      eLpNorm (fun x => gradient (φ j : Space n → ℝ) x - g x) P ν := by
    apply eLpNorm_congr_ae
    filter_upwards [hZae j, hGae] with x hx hy
    rw [hx, hy]
  have hconv : Tendsto Z atTop (𝓝 G) := by
    apply tendsto_Lp_of_eLpNorm
    simp_rw [hnorm]
    exact hφg
  let L : Lp (Space n) P ν →L[ℝ] ℝ :=
    ((innerSL ℝ).lpPairing ν P Q).flip (hF.toLp F)
  have hLapply (U : Lp (Space n) P ν) : L U = ∫ x, ⟪F x, U x⟫_ℝ ∂ν := by
    rw [show L U = (innerSL ℝ).lpPairing ν P Q U (hF.toLp F) from rfl,
      ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hF.coeFn_toLp] with x hx
    change ⟪U x, hF.toLp F x⟫_ℝ = ⟪F x, U x⟫_ℝ
    rw [hx, real_inner_comm]
  have hLzero (j : ℕ) : L (Z j) = 0 := by
    rw [hLapply]
    calc
      (∫ x, ⟪F x, Z j x⟫_ℝ ∂ν) =
          ∫ x, ⟪F x, gradient (φ j : Space n → ℝ) x⟫_ℝ ∂ν := by
        apply integral_congr_ae
        filter_upwards [hZae j] with x hx
        rw [hx]
      _ = ∫ x : Space n, ⟪F x, gradient (φ j : Space n → ℝ) x⟫_ℝ := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        have hout : x ∉ tsupport (φ j : Space n → ℝ) := fun ht => hx ((φ j).tsupport_subset ht)
        have hgzero : gradient (φ j : Space n → ℝ) x = 0 := by
          change (InnerProductSpace.toDual ℝ (Space n)).symm
            (fderiv ℝ (φ j : Space n → ℝ) x) = 0
          rw [fderiv_of_notMem_tsupport ℝ hout, map_zero]
        rw [hgzero, inner_zero_right]
      _ = 0 := hzero (φ j)
  have hlim : Tendsto (fun j => L (Z j)) atTop (𝓝 (L G)) :=
    (L.continuous.tendsto G).comp hconv
  have hzlim : Tendsto (fun j => L (Z j)) atTop (𝓝 0) := by
    simp_rw [hLzero]
    exact tendsto_const_nhds
  have hLG : L G = 0 := tendsto_nhds_unique hlim hzlim
  have hi : Integrable (fun x => ⟪g x, F x⟫_ℝ) ν :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hmem.gradient_memLp hF)
  refine ⟨hi.congr (Eventually.of_forall fun x => real_inner_comm _ _), ?_⟩
  have hLg : L G = ∫ x, ⟪F x, g x⟫_ℝ ∂ν := (hLapply G).trans (by
    apply integral_congr_ae
    filter_upwards [hGae] with x hx
    rw [hx])
  exact hLg.symm.trans hLG

set_option maxHeartbeats 1500000 in
theorem isWeakSolution_of_compact_tests_and_flux_memLp
    (p : ℝ) (hp : 1 < p) (γ u : Space n → ℝ) (g : Space n → Space n)
    (hu : MemW1p Ω p u g)
    (hflux : MemLp (fun x => flux p (γ x) (g x))
      (GraphDistribution.dualExponent (ENNReal.ofReal p)) (domainMeasure Ω))
    (hzero : ∀ φ : SmoothTest Ω,
      (∫ x : Space n, ⟪flux p (γ x) (g x), gradient (φ : Space n → ℝ) x⟫_ℝ) = 0) :
    IsWeakSolution Ω p γ u g := by
  refine ⟨hp, hu, ?_⟩
  intro v h hv ht
  obtain ⟨hi, hz⟩ := inner_integral_zero_of_compact_tests p hp
    (fun x => flux p (γ x) (g x)) hflux hzero v h hv ht
  have hformula : fluxPairDensity p γ g h = fun x => ⟪flux p (γ x) (g x), h x⟫_ℝ := by
    funext x
    simp only [fluxPairDensity, flux, real_inner_smul_left]
  exact ⟨hformula ▸ hi, hformula ▸ hz⟩


end WeightedCalderon.Nonlinear
