module
public import PlanarLogMatrixPointIdentity
public import ScalarMatrixGermLocality
import Mathlib.Tactic

/-! Genuine localization of the logarithm point-source test identity.
Actual compact smooth coefficient germs are constructed and eliminated from the
conclusion. The original coefficient need only be smooth on the actual open
test room. No operator identity, Green asymptotic or extension certificate is
supplied. New assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory PotentialTheory
open scoped ContDiff Topology BigOperators Distributions
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local instance : NormedSpace ℝ ℝ := NormedField.toNormedSpace
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem planarRegularizedCoefficientResidual_coeff_germ
    (a b : Fin 2 → Fin 2 → E → ℝ) (eps : ℝ) (x : E)
    (hab : ∀ i j,a i j =ᶠ[𝓝 x] b i j) :
    planarRegularizedCoefficientResidual a eps x = planarRegularizedCoefficientResidual b eps x := by
  unfold planarRegularizedCoefficientResidual
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [(hab i j).eq_of_nhds,
    PDE.partialDeriv_eq_of_fderiv_eq ((hab i j).fderiv_eq (𝕜 := ℝ)) i]

theorem planarCoefficientResidual_coeff_germ
    (a b : Fin 2 → Fin 2 → E → ℝ) (x : E)
    (hab : ∀ i j,a i j =ᶠ[𝓝 x] b i j) :
    planarCoefficientResidual a x = planarCoefficientResidual b x := by
  unfold planarCoefficientResidual
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [(hab i j).eq_of_nhds,
    PDE.partialDeriv_eq_of_fderiv_eq ((hab i j).fderiv_eq (𝕜 := ℝ)) i]

theorem local_planar_logarithm_matrix_compact_point_identity
    (S : Set E) (hS : IsOpen S)
    (b : Fin 2 → Fin 2 → E → ℝ) (hb : ∀ i j, ContDiffOn ℝ ∞ (b i j) S)
    (phi : E → ℝ) (hphi : ContDiff ℝ ∞ phi) (hc : HasCompactSupport phi)
    (hsupp : tsupport phi ⊆ S) (C : ℝ) (hC : 0 ≤ C)
    (hBound : ∀ eps : ℝ, eps ≠ 0 → ∀ x ∈ tsupport phi,
      |planarRegularizedCoefficientResidual b eps x| ≤ C) :
    (∫ x,fundamentalSolution 2 x *
      scalarMatrixNegativeDivergence
        (fun i j y => (if i = j then 1 else 0) + b j i y) phi x) =
      phi 0 + ∫ x,planarCoefficientResidual b x * phi x := by
  have hGerm (i j : Fin 2) := exists_global_compact_smooth_function_germ
    S (tsupport phi) hS hc hsupp (b i j) (hb i j)
  choose B hB using hGerm
  let bG : Fin 2 → Fin 2 → E → ℝ := fun i j => (B i j : E → ℝ)
  have hbG (i j : Fin 2) : ContDiff ℝ ∞ (bG i j) := (B i j).contDiff
  have hBGerm (x : E) (hx : x ∈ tsupport phi) (i j : Fin 2) :
      bG i j =ᶠ[𝓝 x] b i j := hB i j x hx
  have hBoundG (eps : ℝ) (heps : eps ≠ 0) (x : E) (hx : x ∈ tsupport phi) :
      |planarRegularizedCoefficientResidual bG eps x| ≤ C := by
    rw [planarRegularizedCoefficientResidual_coeff_germ bG b eps x (hBGerm x hx)]
    exact hBound eps heps x hx
  have hPoint := planar_logarithm_matrix_compact_point_identity bG hbG phi hphi hc C hC hBoundG
  have hLeft :
      (∫ x,fundamentalSolution 2 x * scalarMatrixNegativeDivergence
        (fun i j y => (if i = j then 1 else 0) + bG j i y) phi x) =
      ∫ x,fundamentalSolution 2 x * scalarMatrixNegativeDivergence
        (fun i j y => (if i = j then 1 else 0) + b j i y) phi x := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      by_cases hx : x ∈ tsupport phi
      · apply congrArg (fun t : ℝ => fundamentalSolution 2 x * t)
        apply scalarMatrixNegativeDivergence_coeff_germ
        intro i j
        filter_upwards [hBGerm x hx j i] with y hy
        exact congrArg (fun t : ℝ => (if i = j then 1 else 0) + t) hy
      · have h1 := scalarMatrixNegativeDivergence_zero_off_tsupport
          (fun i j y => (if i = j then 1 else 0) + bG j i y) phi x hx
        have h2 := scalarMatrixNegativeDivergence_zero_off_tsupport
          (fun i j y => (if i = j then 1 else 0) + b j i y) phi x hx
        simpa only [h1,h2]
  have hRight : (∫ x,planarCoefficientResidual bG x * phi x) =
      ∫ x,planarCoefficientResidual b x * phi x := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      by_cases hx : x ∈ tsupport phi
      · exact congrArg (fun t : ℝ => t * phi x)
          (planarCoefficientResidual_coeff_germ bG b x (hBGerm x hx))
      · have hz : phi x = 0 := image_eq_zero_of_notMem_tsupport hx
        simp only [hz,mul_zero]
  exact hLeft.symm.trans (hPoint.trans (congrArg (fun t : ℝ => phi 0 + t) hRight))

end WeightedCalderon.DistributionRegularity
