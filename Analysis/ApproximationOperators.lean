module

public import FirstTransport
public import EuclideanWave

/-!
# Literal slow/fast operators for the finite nonlinear approximation

The definitions are the actual Euclidean gradient, Fréchet derivative,
and divergence expressions in source equations (4.2)--(4.5). No equation
or Taylor coefficient is assumed in these definitions. The gradient
identity is derived by the product and chain rules.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open scoped InnerProductSpace ContDiff

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def fastProfileDerivative (W : EuclideanSpace ℝ ι × ℝ → ℝ)
    (z : EuclideanSpace ℝ ι × ℝ) : ℝ :=
  deriv (fun s => W (z.1, s)) z.2

def slowProfileGradient (W : EuclideanSpace ℝ ι × ℝ → ℝ)
    (z : EuclideanSpace ℝ ι × ℝ) : EuclideanSpace ℝ ι :=
  gradient (fun x => W (x, z.2)) z.1

def approximationPhase (h : ℝ) (b : ι) (theta : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ := waveCoordinate b x / h + theta x

def approximationExponent (h : ℝ) (a : ι) (ell : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ := waveCoordinate a x / h + ell x

def approximationWave (h : ℝ) (a b : ι) (ell theta : EuclideanSpace ℝ ι → ℝ)
    (W : EuclideanSpace ℝ ι × ℝ → ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  Real.exp (approximationExponent h a ell x) * W (x, approximationPhase h b theta x)

def normalizedApproximationGradient (h : ℝ) (a b : ι)
    (ell theta : EuclideanSpace ℝ ι → ℝ) (W : EuclideanSpace ℝ ι × ℝ → ℝ)
    (z : EuclideanSpace ℝ ι × ℝ) : EuclideanSpace ℝ ι :=
  W z • EuclideanSpace.basisFun ι ℝ a +
    fastProfileDerivative W z • EuclideanSpace.basisFun ι ℝ b +
    h • (slowProfileGradient W z + W z • gradient ell z.1 +
      fastProfileDerivative W z • gradient theta z.1)

/-- The derivative on the product splits into its actual slow gradient
and actual derivative in the independent fast variable. -/
theorem fderiv_profile_split (W : EuclideanSpace ℝ ι × ℝ → ℝ)
    (x : EuclideanSpace ℝ ι) (s : ℝ) (hW : DifferentiableAt ℝ W (x, s))
    (v : EuclideanSpace ℝ ι) (t : ℝ) :
    fderiv ℝ W (x, s) (v, t) =
      ⟪slowProfileGradient W (x, s), v⟫_ℝ + fastProfileDerivative W (x, s) * t := by
  have hi : HasFDerivAt (fun y : EuclideanSpace ℝ ι => (y, s))
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ ι) ℝ) x := by
    convert! ((ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ ι) ℝ).hasFDerivAt
      (x := x)).add_const (0, s) using 1 <;> ext <;> simp
  have ht : HasDerivAt (fun r : ℝ => (x, r)) (0, 1) s := by
    convert! ((ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ ι) ℝ).hasDerivAt
      (x := s)).add_const (x, 0) using 1 <;> ext <;> simp
  have hs : fderiv ℝ (fun y => W (y, s)) x =
      (fderiv ℝ W (x, s)).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ ι) ℝ) := by
    convert! (hW.hasFDerivAt.comp x hi).fderiv using 1
  have hf : deriv (fun r => W (x, r)) s = fderiv ℝ W (x, s) (0, 1) := by
    convert! (hW.hasFDerivAt.comp_hasDerivAt s ht).deriv using 1
  dsimp only [slowProfileGradient, fastProfileDerivative]
  rw [inner_gradient_left, hs, hf, ContinuousLinearMap.comp_apply]
  have hsplit : (v, t) = (v, (0 : ℝ)) + t • ((0 : EuclideanSpace ℝ ι), (1 : ℝ)) := by
    ext <;> simp
  rw [hsplit, map_add, map_smul]
  simp [mul_comm]

/-- Exact normalized gradient identity (4.3), for the literal composed
ansatz and the actual Euclidean gradient. -/
theorem approximationWave_hasGradientAt (h : ℝ) (hh : h ≠ 0) (a b : ι)
    (ell theta : EuclideanSpace ℝ ι → ℝ) (W : EuclideanSpace ℝ ι × ℝ → ℝ)
    (x : EuclideanSpace ℝ ι) (hell : DifferentiableAt ℝ ell x)
    (htheta : DifferentiableAt ℝ theta x)
    (hW : DifferentiableAt ℝ W (x, approximationPhase h b theta x)) :
    HasGradientAt (approximationWave h a b ell theta W)
      ((Real.exp (approximationExponent h a ell x) / h) •
        normalizedApproximationGradient h a b ell theta W (x, approximationPhase h b theta x)) x := by
  have hxa : HasFDerivAt (fun y => waveCoordinate a y / h) (h⁻¹ • waveCoordinate a) x := by
    have heq : (fun y => waveCoordinate a y / h) = ⇑((h⁻¹ : ℝ) • waveCoordinate a) := by
      funext y
      change waveCoordinate a y / h = h⁻¹ * waveCoordinate a y
      ring
    rw [heq]
    exact ((h⁻¹ : ℝ) • waveCoordinate a).hasFDerivAt
  have hxb : HasFDerivAt (fun y => waveCoordinate b y / h) (h⁻¹ • waveCoordinate b) x := by
    have heq : (fun y => waveCoordinate b y / h) = ⇑((h⁻¹ : ℝ) • waveCoordinate b) := by
      funext y
      change waveCoordinate b y / h = h⁻¹ * waveCoordinate b y
      ring
    rw [heq]
    exact ((h⁻¹ : ℝ) • waveCoordinate b).hasFDerivAt
  have hlog := hxa.add hell.hasFDerivAt
  have hphase := hxb.add htheta.hasFDerivAt
  have hpair := (hasFDerivAt_id x).prodMk hphase
  have hcomp := hW.hasFDerivAt.comp x hpair
  have hfull := hlog.exp.mul hcomp
  apply hasGradientAt_iff_hasFDerivAt.mpr
  convert! hfull using 1
  ext v
  simp only [normalizedApproximationGradient, InnerProductSpace.toDual_apply_apply,
    inner_add_left, inner_smul_left, inner_gradient_left,
    add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  rw [fderiv_profile_split W x _ hW]
  simp [slowProfileGradient, fastProfileDerivative, inner_gradient_left,
    waveCoordinate, InnerProductSpace.toDual_apply_apply, approximationExponent, approximationPhase,
    Function.comp_apply, smul_eq_mul] <;> field_simp [hh] <;> ring

theorem gradient_approximationWave (h : ℝ) (hh : h ≠ 0) (a b : ι)
    (ell theta : EuclideanSpace ℝ ι → ℝ) (W : EuclideanSpace ℝ ι × ℝ → ℝ)
    (x : EuclideanSpace ℝ ι) (hell : DifferentiableAt ℝ ell x)
    (htheta : DifferentiableAt ℝ theta x)
    (hW : DifferentiableAt ℝ W (x, approximationPhase h b theta x)) :
    gradient (approximationWave h a b ell theta W) x =
      (Real.exp (approximationExponent h a ell x) / h) •
        normalizedApproximationGradient h a b ell theta W (x, approximationPhase h b theta x) :=
  (approximationWave_hasGradientAt h hh a b ell theta W x hell htheta hW).gradient

def normalizedApproximationFlux (p h : ℝ) (a b : ι)
    (ell theta : EuclideanSpace ℝ ι → ℝ) (W : EuclideanSpace ℝ ι × ℝ → ℝ)
    (z : EuclideanSpace ℝ ι × ℝ) : EuclideanSpace ℝ ι :=
  flux p 1 (normalizedApproximationGradient h a b ell theta W z)

/-- The literal independent-variable residual in source equation (4.5).
The two divergence terms use actual derivatives of the actual flux. -/
def independentApproximationResidual (p h : ℝ) (a b : ι)
    (logWeight ell theta : EuclideanSpace ℝ ι → ℝ)
    (W : EuclideanSpace ℝ ι × ℝ → ℝ) (z : EuclideanSpace ℝ ι × ℝ) : ℝ :=
  ⟪(p - 1) • EuclideanSpace.basisFun ι ℝ a +
      h • (gradient logWeight z.1 + (p - 1) • gradient ell z.1),
    normalizedApproximationFlux p h a b ell theta W z⟫_ℝ +
  ⟪EuclideanSpace.basisFun ι ℝ b,
    deriv (fun s => normalizedApproximationFlux p h a b ell theta W (z.1, s)) z.2⟫_ℝ +
  h * euclideanDivergence (fun x => normalizedApproximationFlux p h a b ell theta W (x, z.2)) z.1 +
  h * ⟪gradient theta z.1,
    deriv (fun s => normalizedApproximationFlux p h a b ell theta W (z.1, s)) z.2⟫_ℝ

end

end WeightedCalderon.Profile
