module

public import EllipticPdes.SobolevP.PLaplacian

/-!
# Direct minimisation of the actual affine Lp gradient energy

For an actual bounded linear map A into an actual vector Lp space, an actual
background G in that Lp space and a proved lower norm bound for A, the actual
functional U ↦ ‖AU+G‖^p/p attains a minimum on a reflexive domain. Its actual
integral Gateaux derivative is proved to vanish in every direction.

This reusable functional-analysis statement does not postulate a PDE solution
or minimisation theorem. In the intended weighted Sobolev application, the
domain is the actual zero-trace graph, A is the gradient mapped into weighted
Lp and the lower norm bound comes from quantitative Poincare. Those concrete
identifications are separate obligations, not assumptions disguised as a PDE.

The direct method, Lp real-power integral identities and differentiation under
the integral are reused from Alejandro Soto Franco's EllipticPDE, commit
216a5e796a8296878a5fe70b9bb4cfa4d0ea6538, Apache-2.0.
Author of the new application: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.AffineLp

open EllipticPdes MeasureTheory Set Filter
open scoped ENNReal Topology InnerProductSpace

variable {X H α : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace α]
    {ν : Measure α} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

/-- Actual affine Lp p-energy, with p a real exponent. -/
def affineEnergy (A : X →L[ℝ] Lp H (ENNReal.ofReal p) ν)
    (G : Lp H (ENNReal.ofReal p) ν) (U : X) : ℝ :=
  (1 / p) * ‖A U + G‖ ^ p

theorem affineEnergy_continuous (hp : 1 < p)
    (A : X →L[ℝ] Lp H (ENNReal.ofReal p) ν) (G : Lp H (ENNReal.ofReal p) ν) :
    Continuous (affineEnergy A G) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  exact (((A.continuous.add continuous_const).norm.rpow_const
    (fun _ => Or.inr hp0.le)).const_mul (1 / p))

theorem affineEnergy_convex (hp : 1 < p)
    (A : X →L[ℝ] Lp H (ENNReal.ofReal p) ν) (G : Lp H (ENNReal.ofReal p) ν) :
    ConvexOn ℝ univ (affineEnergy A G) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  refine ⟨convex_univ, ?_⟩
  intro U _ V _ s t hs ht hst
  have haffine : A (s • U + t • V) + G = s • (A U + G) + t • (A V + G) := by
    simp only [map_add, map_smul]
    calc
      s • A U + t • A V + G = s • A U + t • A V + (s + t) • G := by rw [hst, one_smul]
      _ = s • (A U + G) + t • (A V + G) := by module
  have hnorm := PLap.norm_rpow_combo_le hp.le (A U + G) (A V + G) hs ht hst
  unfold affineEnergy
  rw [haffine]
  simp only [smul_eq_mul]
  have hscaled := mul_le_mul_of_nonneg_left hnorm (show 0 ≤ 1 / p by positivity)
  convert hscaled using 1 <;> ring

/-- A proved lower bound for A gives actual coercivity, including the
arbitrary background shift G. -/
theorem affineEnergy_coercive (hp : 1 < p)
    (A : X →L[ℝ] Lp H (ENNReal.ofReal p) ν) (G : Lp H (ENNReal.ofReal p) ν)
    (K : ℝ) (hK : 0 < K) (hA : ∀ U, ‖U‖ ≤ K * ‖A U‖) :
    Tendsto (affineEnergy A G) (Bornology.cobounded X) atTop := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hlow : Tendsto (fun U : X => ‖U‖ / K - ‖G‖) (Bornology.cobounded X) atTop := by
    refine tendsto_atTop.mpr (fun b => ?_)
    filter_upwards [tendsto_norm_cobounded_atTop.eventually
      (eventually_ge_atTop (K * (b + ‖G‖)))] with U hU
    have hb : b + ‖G‖ ≤ ‖U‖ / K := (le_div_iff₀ hK).mpr (by nlinarith [hU])
    linarith
  have hbound (U : X) : ‖U‖ / K - ‖G‖ ≤ ‖A U + G‖ := by
    have hfirst : ‖U‖ / K ≤ ‖A U‖ := (div_le_iff₀ hK).mpr (by simpa [mul_comm] using hA U)
    have hsecond : ‖A U‖ ≤ ‖A U + G‖ + ‖G‖ := by
      simpa using norm_sub_le (A U + G) G
    linarith
  have hnorm : Tendsto (fun U => ‖A U + G‖) (Bornology.cobounded X) atTop :=
    tendsto_atTop_mono hbound hlow
  exact ((tendsto_rpow_atTop hp0).comp hnorm).const_mul_atTop (by positivity : 0 < 1 / p)

/-- The actual directional derivative of the affine Lp p-energy, represented
by the actual integrable nonlinear flux pairing, including zero vectors. -/
theorem hasDerivAt_affineEnergy_line (hp : 1 < p)
    (A : X →L[ℝ] Lp H (ENNReal.ofReal p) ν) (G : Lp H (ENNReal.ofReal p) ν)
    (U V : X) :
    HasDerivAt (fun t : ℝ => affineEnergy A G (U + t • V))
      (∫ x, ‖(A U + G) x‖ ^ (p - 2) * ⟪(A U + G) x, A V x⟫_ℝ ∂ν) 0 := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hline : (fun t : ℝ => affineEnergy A G (U + t • V)) =
      fun t => (1 / p) * ∫ x, ‖(A U + G) x + t • A V x‖ ^ p ∂ν := by
    funext t
    unfold affineEnergy
    have haffine : A (U + t • V) + G = (A U + G) + t • A V := by
      simp only [map_add, map_smul]
      abel
    rw [haffine, ← PLap.integral_norm_rpow_eq hp (A U + G + t • A V)]
    congr 1
    exact PLap.integral_norm_rpow_add_smul (LinearIsometryEquiv.refl ℝ H) (A U + G) (A V) t
  rw [hline]
  convert (PLap.hasDerivAt_integral_norm_rpow hp (Lp.memLp (A U + G))
    (Lp.memLp (A V))).const_mul (1 / p) using 1
  field_simp

/-- Actual existence of a global minimiser and its actual weak first
variation. Reflexivity and the explicit lower norm bound are the precise
functional-analysis inputs; no existence or variational conclusion is a
premise. -/
theorem exists_minimizer_and_stationary (hp : 1 < p) (hX : Analysis.IsReflexive X)
    (A : X →L[ℝ] Lp H (ENNReal.ofReal p) ν) (G : Lp H (ENNReal.ofReal p) ν)
    (K : ℝ) (hK : 0 < K) (hA : ∀ U, ‖U‖ ≤ K * ‖A U‖) :
    ∃ U : X, (∀ V : X, affineEnergy A G U ≤ affineEnergy A G V) ∧
      ∀ V : X,
        Integrable (fun x => ‖(A U + G) x‖ ^ (p - 2) * ⟪(A U + G) x, A V x⟫_ℝ) ν ∧
          (∫ x, ‖(A U + G) x‖ ^ (p - 2) * ⟪(A U + G) x, A V x⟫_ℝ ∂ν) = 0 := by
  obtain ⟨U, _, hmin⟩ := exists_isMinOn_of_convex hX isClosed_univ Set.univ_nonempty
    (affineEnergy_convex hp A G)
    ((affineEnergy_continuous hp A G).lowerSemicontinuous.lowerSemicontinuousOn univ)
    (by simpa only [principal_univ, inf_top_eq] using affineEnergy_coercive hp A G K hK hA)
  refine ⟨U, fun V => hmin (mem_univ V), ?_⟩
  intro V
  refine ⟨PLap.integrable_pair hp (Lp.memLp (A U + G)) (Lp.memLp (A V)), ?_⟩
  have hlocal : IsLocalMin (fun t : ℝ => affineEnergy A G (U + t • V)) 0 := by
    apply Eventually.of_forall
    intro t
    have hineq : affineEnergy A G U ≤ affineEnergy A G (U + t • V) :=
      hmin (mem_univ (U + t • V))
    simpa only [zero_smul, add_zero] using hineq
  exact hlocal.hasDerivAt_eq_zero (hasDerivAt_affineEnergy_line hp A G U V)

end WeightedCalderon.AffineLp

end
