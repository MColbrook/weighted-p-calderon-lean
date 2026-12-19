module

public import CompactParameterSmooth
public import SpatialFamilyJets

/-! Every actual spatial Frechet derivative commutes with integration over
one genuine compact parameter set. Local domination is derived by the
proved compact-parameter differentiation theorem at each order; no
interchange or derivative-integrability certificate is an input.
AI-author Codex AI; Mathlib/PDEAtlas calculus and
Bochner CLM integration retain Apache-2.0 attribution. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

@[expose] public section
noncomputable section

namespace WeightedCalderon.Parametric

open MeasureTheory Set
open scoped ContDiff

variable {X G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {n : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin n)

theorem iteratedFDeriv_compactIntegral_spatial
    (F : Y × X → G) (hF : ContDiff ℝ ∞ F)
    (L : Set Y) (hL : IsCompact L) (j : ℕ) (x : X) :
    iteratedFDeriv ℝ j (fun z => ∫ y in L, F (y,z)) x =
      ∫ y in L, iteratedFDeriv ℝ j (fun z => F (y,z)) x := by
  induction j generalizing x with
  | zero =>
      have hI : IntegrableOn (fun y => F (y,x)) L :=
        (hF.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_compact hL
      simp only [iteratedFDeriv_zero_eq_comp,Function.comp_def]
      convert! (
        (((continuousMultilinearCurryFin0 ℝ X G).symm :
          G →L[ℝ] (X [×0]→L[ℝ] G )).integral_comp_comm hI).symm) using 1
  | succ j ih =>
      let H : X × Y → (X [×j]→L[ℝ] G) := fun z =>
        iteratedFDeriv ℝ j (fun t => F (z.2,t)) z.1
      have hH : ContDiff ℝ ∞ H :=
        (contDiff_spatial_iteratedFDeriv F hF j).comp (contDiff_snd.prodMk contDiff_fst)
      let C : (X →L[ℝ] (X [×j]→L[ℝ] G)) →L[ℝ] (X [×(j+1)]→L[ℝ] G) :=
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => X) G).symm
      have hEq : iteratedFDeriv ℝ j (fun z => ∫ y in L, F (y,z)) =
          (fun z => ∫ y in L, H (z,y)) := funext ih
      have hD : fderiv ℝ (iteratedFDeriv ℝ j (fun z => ∫ y in L, F (y,z))) x =
          ∫ y in L, compactPartialFirst H (x,y) := by
        rw [hEq]
        exact (hasFDerivAt_compactIntegral H hH L hL x).fderiv
      have hI : IntegrableOn (fun y => compactPartialFirst H (x,y)) L :=
        ((compactPartialFirst_contDiff H hH).continuous.comp
          (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact hL
      have hp (y : Y) : C (compactPartialFirst H (x,y)) =
          iteratedFDeriv ℝ (j+1) (fun z => F (y,z)) x := by
        rw [← (compactPartialFirst_hasFDerivAt H hH x y).fderiv]
        simp only [C,H,iteratedFDeriv_succ_eq_comp_left,Function.comp_def]
        ext m
        rfl
      calc
        _ = C (fderiv ℝ (iteratedFDeriv ℝ j (fun z => ∫ y in L, F (y,z))) x) := by
          simp only [C,iteratedFDeriv_succ_eq_comp_left,Function.comp_def]
          ext m
          rfl
        _ = C (∫ y in L, compactPartialFirst H (x,y)) := congrArg C hD
        _ = ∫ y in L, C (compactPartialFirst H (x,y)) := (C.integral_comp_comm hI).symm
        _ = _ := integral_congr_ae (Filter.Eventually.of_forall hp)


end WeightedCalderon.Parametric
end
