module

public import ActualSobolevCoefficientBundle
public import SobolevFluxNonlinearity
public import TransformedFluxRemainder
public import RelativeGradientRescaling
public import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates

/-!
# Almost-everywhere identification of the genuine nonlinear remainder flux

The Sobolev products and scalar composition are evaluated at their actual
representatives. The scalar reaction agreement is the proved small-ball
agreement of the root nonlinear construction. No flux or linearization
identity is an assumed analytic bridge.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set SobolevSpace
open SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.Profile
open scoped ENNReal Sobolev ContDiff InnerProductSpace

variable {n k : ℕ} [NeZero n]

theorem euclidean_clm_coordinate (J : Space n →L[ℝ] Space n) (V : Space n) (i : Fin n) :
    J V i = ∑ j : Fin n, J (EuclideanSpace.basisFun (Fin n) ℝ j) i * V j := by
  have he := congrArg (waveCoordinate i) (EuclideanSpace.map_eq_sum_smul_single J V)
  simpa only [map_sum, map_smul, waveCoordinate_apply, smul_eq_mul,
    EuclideanSpace.basisFun_apply, mul_comm] using he

theorem euclidean_adjoint_coordinate (J : Space n →L[ℝ] Space n)
    (V : Space n) (i : Fin n) :
    J.adjoint V i = ∑ j : Fin n, J (EuclideanSpace.basisFun (Fin n) ℝ i) j * V j := by
  rw [← EuclideanSpace.basisFun_inner (Fin n) ℝ (J.adjoint V) i, real_inner_comm,
    J.adjoint_inner_left, EuclideanSpace.real_inner_eq_sum]
  exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

theorem euclidean_norm_sq_eq_sum_mul (W : Space n) :
    ‖W‖ ^ 2 = ∑ i : Fin n, W i * W i := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.real_inner_eq_sum]

theorem factoredFluxRemainder_coordinate (p : ℝ) (Q W : Space n) (i : Fin n) :
    factoredFluxRemainder p Q W i =
      ‖Q‖ ^ (p - 2) *
        (Q i * (RelativeFlux.powerReaction p (RelativeFlux.squareIncrement Q W) -
          ((p - 2) / 2) * RelativeFlux.squareIncrement Q W) +
          RelativeFlux.powerReaction p (RelativeFlux.squareIncrement Q W) * W i +
          ((p - 2) / 2) * Q i * ‖Q‖ ^ (-2 : ℝ) * ∑ j : Fin n, W j * W j) := by
  have hpow : ‖Q‖ ^ (-2 : ℝ) = (‖Q‖ ^ 2)⁻¹ := by
    rw [Real.rpow_neg (norm_nonneg Q), Real.rpow_two]
  simp only [factoredFluxRemainder, RelativeFlux.powerTaylorRemainder,
    RelativeFlux.powerReaction, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
    hpow, div_eq_mul_inv, euclidean_norm_sq_eq_sum_mul]
  ring

def sobolevRemainderFlux (hk : (n : ℝ) < 2 * ((k + 1 : ℕ) : ℝ))
    (p : ℝ) (axis : Fin n) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hf0 : f 0 = 0)
    (B : FluxCoefficientGraphs n k) (U : WholeHk n (k + 2)) :
    Fin n → WholeHk n (k + 1) :=
  scalarFamilyMultiplierCLM B.w (matrixSobolevCLM B.J (fun i =>
    sobolevFluxRemainderComponent hk f hf hf0 ((p - 2) / 2) B.q B.g B.a
      (transformedJetCLM axis B.J U) i))

theorem fullSobolevNonlinearity_eq_normalizedDivergence
    (hk : (n : ℝ) < 2 * ((k + 1 : ℕ) : ℝ))
    (p : ℝ) (axis : Fin n) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hf0 : f 0 = 0)
    (B : FluxCoefficientGraphs n k) (U : WholeHk n (k + 2)) :
    fullSobolevNonlinearity hk p axis f hf hf0 B.J B.q B.g B.a B.w B.b U =
      normalizedSobolevDivergenceCLM p axis B.b
        (sobolevRemainderFlux hk p axis f hf hf0 B U) := rfl

set_option maxHeartbeats 800000 in
theorem sobolevRemainderFlux_ae
    (hk : (n : ℝ) < 2 * ((k + 1 : ℕ) : ℝ))
    (p : ℝ) (axis : Fin n) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hf0 : f 0 = 0)
    (B : FluxCoefficientGraphs n k) (U : WholeHk n (k + 2))
    (hpower : baseRepresentative
      (scalarSobolevReaction hk f hf hf0
        (sobolevSquareIncrement hk B.q B.g (transformedJetCLM axis B.J U))) =ᵐ[volume]
      (fun x => (1 + baseRepresentative
        (sobolevSquareIncrement hk B.q B.g (transformedJetCLM axis B.J U)) x) ^ ((p - 2) / 2) - 1))
    (u : Space n → ℝ) (hu : ContDiff ℝ 1 u)
    (hurep : u =ᵐ[volume] baseRepresentative U)
    (S : Set (Space n)) (J : Space n → (Space n →L[ℝ] Space n))
    (Q : Space n → Space n) (w : Space n → ℝ)
    (hJ : ∀ i j, ∀ᵐ x ∂volume, x ∈ S →
      baseRepresentative (B.J i j) x = J x (EuclideanSpace.basisFun (Fin n) ℝ j) i)
    (hq : ∀ i, ∀ᵐ x ∂volume, x ∈ S → baseRepresentative (B.q i) x = Q x i)
    (hg : ∀ᵐ x ∂volume, x ∈ S → baseRepresentative B.g x = ‖Q x‖ ^ (-2 : ℝ))
    (ha : ∀ᵐ x ∂volume, x ∈ S → baseRepresentative B.a x = ‖Q x‖ ^ (p - 2))
    (hw : ∀ᵐ x ∂volume, x ∈ S → baseRepresentative B.w x = w x) :
    ∀ᵐ x ∂volume, x ∈ S → ∀ i : Fin n,
      baseRepresentative (sobolevRemainderFlux hk p axis f hf hf0 B U i) x =
        (w x • J x (factoredFluxRemainder p (Q x)
          ((J x).adjoint (relativeGradient axis 1 u x)))) i := by
  classical
  let Z := transformedJetCLM axis B.J U
  let T := sobolevSquareIncrement hk B.q B.g Z
  let R : Fin n → WholeHk n (k + 1) := fun i =>
    sobolevFluxRemainderComponent hk f hf hf0 ((p - 2) / 2) B.q B.g B.a Z i
  have hZ := matrixSobolevCLM_ae (fun i j => B.J j i) (relativeJetCLM axis U)
  have hjet := relativeJetCLM_ae axis U u hu hurep
  have hR := ae_all_iff.mpr (fun i =>
    sobolevFluxRemainderComponent_ae hk f hf hf0 ((p - 2) / 2) B.q B.g B.a Z i)
  have hout := ae_all_iff.mpr (fun i => wkMultiplication_base_ae (k + 1) B.w
    (matrixSobolevCLM B.J R i))
  have hmatrix := matrixSobolevCLM_ae B.J R
  have hJall := ae_all_iff.mpr (fun i => ae_all_iff.mpr (hJ i))
  have hqall := ae_all_iff.mpr hq
  filter_upwards [hZ, hjet, hR, hout, hmatrix, hJall, hqall, hg, ha, hw,
    sobolevSquareIncrement_ae hk B.q B.g Z,
    scalarSobolevReaction_ae hk f hf hf0 T, hpower] with
    x hZ hjet hR hout hmatrix hJ hq hg ha hw hT hreaction hpower
  intro hx
  have hZi (i : Fin n) : baseRepresentative (Z i) x =
      (J x).adjoint (relativeGradient axis 1 u x) i := by
    rw [euclidean_adjoint_coordinate]
    change baseRepresentative (matrixSobolevCLM (fun i j => B.J j i) (relativeJetCLM axis U) i) x = _
    rw [hZ i]
    apply Finset.sum_congr rfl
    intro j _
    rw [hJ j i hx, hjet j]
    have he := WeightedCalderon.CompactTest.relativeGradient_coordinate_eq (1 : ℝ) axis j u x
    simpa only [coordinateDerivative, PDE.partialDeriv, EuclideanSpace.basisFun_apply,
      one_mul, add_comm] using congrArg (fun t : ℝ =>
        J x (EuclideanSpace.basisFun (Fin n) ℝ i) j * t) he.symm
  have hTi : baseRepresentative T x = RelativeFlux.squareIncrement (Q x)
      ((J x).adjoint (relativeGradient axis 1 u x)) := by
    rw [hT, hg hx]
    simp_rw [hq _ hx, hZi]
    rw [RelativeFlux.squareIncrement, EuclideanSpace.real_inner_eq_sum,
      ← euclidean_norm_sq_eq_sum_mul]
    rw [Real.rpow_neg (norm_nonneg _), Real.rpow_two, div_eq_mul_inv]
    ring
  have hscalar : f (baseRepresentative T x) =
      RelativeFlux.powerReaction p (RelativeFlux.squareIncrement (Q x)
        ((J x).adjoint (relativeGradient axis 1 u x))) := by
    change f (baseRepresentative T x) =
      (1 + RelativeFlux.squareIncrement (Q x) ((J x).adjoint (relativeGradient axis 1 u x))) ^ ((p - 2) / 2) - 1
    rw [← hreaction, hpower, hTi]
  have hRi (i : Fin n) : baseRepresentative (R i) x =
      factoredFluxRemainder p (Q x) ((J x).adjoint (relativeGradient axis 1 u x)) i := by
    rw [hR i]
    dsimp only
    rw [ha hx, hq i hx, hg hx, factoredFluxRemainder_coordinate, hscalar, hTi]
    simp_rw [hZi]
  intro i
  change baseRepresentative (wkMultiplication (k + 1) B.w (matrixSobolevCLM B.J R i)) x = _
  rw [hout i, hmatrix i, hw hx, PiLp.smul_apply, smul_eq_mul, euclidean_clm_coordinate]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [hJ i j hx, hRi j]


end WeightedCalderon.Nonlinear
