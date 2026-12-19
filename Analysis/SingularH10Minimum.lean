module

public import SingularH10Form
public import H10LowerGraph
public import SingularQuadraticUniqueness
public import PDE.Spaces.Sobolev.Approximation.Density.Global

/-!
# The literal singular H1-zero-trace minimum

Both changes of variational domain are proved. Finite singular energy gives
an actual H1-zero-trace representative by ellipticity and the proved
truncation/Poincare/Fatou upgrade. Conversely every literal H1-zero-trace
field has the same actual lower-exponent Sobolev graph. The attained unique
minimum is therefore over the manuscript's actual H1-zero-trace class with
the literal critical-set constraint and finite tensor energy.

The fixed-background gradient bound remains an explicit hypothesis. Its
nonlinear global regularity theorem is not asserted by this module.
-/

@[expose] public section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WeightedCalderon.WeakProblem

open EllipticPdes MeasureTheory Filter Set
open scoped InnerProductSpace ENNReal Sobolev
open SobolevSpace.GraphSpace SobolevSpace.Trace.C1

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

theorem exists_H10_of_memW12_hasZeroTrace
    (D : SmoothBoundedDomain (m + 1))
    {u : Space (m + 1) → ℝ} {g : Space (m + 1) → Space (m + 1)}
    (hu : MemW1p D.carrier 2 u g) (hz : HasZeroTrace D.carrier 2 u g) :
    ∃ W : H¹₀((D.carrier : Set (Space (m + 1)))),
      (wkpCoordinateCLM (baseIndex (m + 1) 1) W.val : Space (m + 1) → ℝ) =ᵐ[domainMeasure D.carrier] u ∧
      (wkpGradientCLM W.val : Space (m + 1) → Space (m + 1)) =ᵐ[domainMeasure D.carrier] g := by
  let _ := D.geometricAtlas
  let A := hu.toAtlasSobolev
  let W : H¹₀((D.carrier : Set (Space (m + 1)))) :=
    ⟨domainW1pTwoEquivH1 A, (domainW1pTwoEquivH1_mem_H10_iff A).mpr
      ((hasZeroTrace_iff_atlasW0 hu).mp hz)⟩
  have hb : (wkpCoordinateCLM (baseIndex (m + 1) 1) W.val : Space (m + 1) → ℝ)
      =ᵐ[domainMeasure D.carrier] u := by
    rw [domainW1pTwoEquivH1_coordinate]
    exact hu.toAtlasSobolev_value_ae
  have hd (i : Fin (m + 1)) :
      (wkpCoordinateCLM (singleDerivIndex (m + 1) i) W.val : Space (m + 1) → ℝ)
        =ᵐ[domainMeasure D.carrier] fun x => g x i := by
    rw [domainW1pTwoEquivH1_coordinate]
    simpa only [wkpCoordinateCLM_apply, atlasRows, firstOrderRows_singleDerivIndex] using
      hu.toAtlasSobolev_coordinate_ae (singleDerivIndex (m + 1) i)
  refine ⟨W, hb, ?_⟩
  filter_upwards [wkpGradientCLM_apply_ae W.val, ae_all_iff.mpr hd] with x hx hdx
  ext i
  exact (hx i).trans (hdx i)

def singularH10Admissible (D : SmoothBoundedDomain (m + 1))
    (γ : Space (m + 1) → ℝ) (a : Space (m + 1) → Space (m + 1))
    (G : Lp (Space (m + 1)) (ENNReal.ofReal p) (volume.restrict (D.carrier : Set (Space (m + 1)))))
    (W : H¹₀((D.carrier : Set (Space (m + 1))))) : Prop :=
  (∀ᵐ x ∂domainMeasure D.carrier, a x = 0 → G x + wkpGradientCLM W.val x = 0) ∧
    Integrable (fun x => ⟪G x + wkpGradientCLM W.val x,
      fluxDerivative p (γ x) (a x) (G x + wkpGradientCLM W.val x)⟫_ℝ) (domainMeasure D.carrier)

def singularH10Cost (D : SmoothBoundedDomain (m + 1))
    (γ : Space (m + 1) → ℝ) (a : Space (m + 1) → Space (m + 1))
    (G : Lp (Space (m + 1)) (ENNReal.ofReal p) (volume.restrict (D.carrier : Set (Space (m + 1)))))
    (W : H¹₀((D.carrier : Set (Space (m + 1))))) : ℝ :=
  ∫ x, ⟪G x + wkpGradientCLM W.val x,
    fluxDerivative p (γ x) (a x) (G x + wkpGradientCLM W.val x)⟫_ℝ ∂domainMeasure D.carrier

theorem singularH10_graph_correspondence
    (D : SmoothBoundedDomain (m + 1))
    (γ : Space (m + 1) → ℝ) (a : Space (m + 1) → Space (m + 1))
    (G : Lp (Space (m + 1)) (ENNReal.ofReal p) (volume.restrict (D.carrier : Set (Space (m + 1)))))
    (W : H¹₀((D.carrier : Set (Space (m + 1)))))
    (V : W1p0 (ENNReal.ofReal p) volume (D.carrier : Set (Space (m + 1))))
    (hgrad : graphGradient (Ω := D.carrier) (p := p) V =ᵐ[domainMeasure D.carrier]
      (wkpGradientCLM W.val : Space (m + 1) → Space (m + 1))) :
    (singularH10Admissible D γ a G W ↔ SingularRecovery.IsAdmissible γ a G V) ∧
      singularH10Cost D γ a G W = SingularRecovery.quadraticCost γ a G V := by
  have hsum : (fun x => (G + DirichletGraph.vectorGradient V) x) =ᵐ[domainMeasure D.carrier]
      (fun x => G x + wkpGradientCLM W.val x) := by
    filter_upwards [Lp.coeFn_add G (DirichletGraph.vectorGradient V), hgrad] with x hs hg
    exact hs.trans (congrArg (fun z => G x + z) hg)
  have hQ : (fun x => ⟪(G + DirichletGraph.vectorGradient V) x,
      fluxDerivative p (γ x) (a x) ((G + DirichletGraph.vectorGradient V) x)⟫_ℝ) =ᵐ[domainMeasure D.carrier]
      (fun x => ⟪G x + wkpGradientCLM W.val x,
        fluxDerivative p (γ x) (a x) (G x + wkpGradientCLM W.val x)⟫_ℝ) :=
    hsum.mono (fun x hx => congrArg (fun z => ⟪z, fluxDerivative p (γ x) (a x) z⟫_ℝ) hx)
  constructor
  · constructor
    · intro hW
      refine ⟨?_, hW.2.congr hQ.symm⟩
      filter_upwards [hW.1, hsum] with x hc hs hax
      exact hs.trans (hc hax)
    · intro hV
      refine ⟨?_, hV.2.congr hQ⟩
      filter_upwards [hV.1, hsum] with x hc hs hax
      exact hs.symm.trans (hc hax)
  · exact (integral_congr_ae hQ).symm

theorem exists_unique_singularH10_minimizer
    (D : SmoothBoundedDomain (m + 1)) (hp : 1 < p) (hp2 : p < 2)
    (c C M : ℝ) (hc : 0 < c) (hC : 0 ≤ C) (hM : 0 < M)
    (γ : Space (m + 1) → ℝ) (a : Space (m + 1) → Space (m + 1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (hγlo : ∀ᵐ x ∂domainMeasure D.carrier, c ≤ γ x)
    (hγhi : ∀ᵐ x ∂domainMeasure D.carrier, γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) (domainMeasure D.carrier))
    (haBound : ∀ᵐ x ∂domainMeasure D.carrier, ‖a x‖ ≤ M)
    (G : Lp (Space (m + 1)) (ENNReal.ofReal p) (volume.restrict (D.carrier : Set (Space (m + 1)))))
    (hG : SingularRecovery.IsAdmissible γ a G (0 : W1p0 (ENNReal.ofReal p) volume (D.carrier : Set (Space (m + 1))))) :
    ∃ W : H¹₀((D.carrier : Set (Space (m + 1)))),
      singularH10Admissible D γ a G W ∧
      singularH10Cost D γ a G W = SingularRecovery.reducedQuadraticCost γ a G ∧
      ∀ Y : H¹₀((D.carrier : Set (Space (m + 1)))), singularH10Admissible D γ a G Y →
        SingularRecovery.reducedQuadraticCost γ a G ≤ singularH10Cost D γ a G Y ∧
        (singularH10Cost D γ a G Y = SingularRecovery.reducedQuadraticCost γ a G ↔ Y = W) := by
  let _ := D.geometricAtlas
  let _ : IsFiniteMeasure (volume.restrict (D.carrier : Set (Space (m + 1)))) := D.domainMeasure_finite
  obtain ⟨V, hV, hmin⟩ := SingularRecovery.exists_quadratic_minimizer c C hp hp2 hc hC D.bounded
    γ a hγm hγlo hγhi ha G ⟨0, hG⟩
  obtain ⟨hu2, hz2⟩ := singular_admissible_memW12_hasZeroTrace D hp hp2 c M hc hM γ a hγm
    ha.aestronglyMeasurable hγlo haBound G hG V hV
  obtain ⟨W, hWvalue, hWgrad⟩ := exists_H10_of_memW12_hasZeroTrace D hu2 hz2
  have hcor := singularH10_graph_correspondence D γ a G W V hWgrad.symm
  refine ⟨W, hcor.1.mpr hV, hcor.2.trans hmin, ?_⟩
  intro Y hY
  obtain ⟨VY, hYvalue, hYgrad⟩ := exists_graph_of_H10 (Ω := D.carrier) hp hp2.le Y
  have hcorY := singularH10_graph_correspondence D γ a G Y VY hYgrad
  have hVY := hcorY.1.mp hY
  refine ⟨?_, ?_⟩
  · rw [hcorY.2]
    exact SingularRecovery.reducedQuadraticCost_le hp γ a
      (hγlo.mono (fun _ hx => (lt_of_lt_of_le hc hx).le)) G VY hVY
  · constructor
    · intro hYmin
      have hVYmin := hcorY.2.symm.trans hYmin
      have heq : VY = V := SingularRecovery.quadratic_minimizer_unique hp D.bounded γ a hγm
        ha.aestronglyMeasurable (hγlo.mono (fun _ hx => lt_of_lt_of_le hc hx)) G VY V hVY hV hVYmin hmin
      rw [heq] at hYvalue
      apply Subtype.ext
      apply WkpSpaceOn.ext_of_base_ae D.carrier.isOpen
      exact hYvalue.symm.trans hWvalue.symm
    · rintro rfl
      exact hcor.2.trans hmin

end WeightedCalderon.WeakProblem

end
