module

public import EuclideanWave
public import ProfileCell

/-!
# Actual nonlinear flux and divergence of the scaled Euclidean Wolff wave
-/

@[expose] public section

namespace WeightedCalderon.Profile

open scoped InnerProductSpace ContDiff

noncomputable section

theorem flux_smul_of_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p γ t : ℝ) (q : E) (ht : 0 < t) :
    flux p γ (t • q) = t ^ (p - 1) • flux p γ q := by
  have hpow : t ^ (p - 2) * t = t ^ (p - 1) := by
    rw [← Real.rpow_add_one ht.ne']
    congr 1
    ring
  unfold flux
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht,
    Real.mul_rpow ht.le (norm_nonneg q), smul_smul, smul_smul]
  congr 1
  calc
    _ = γ * ‖q‖ ^ (p - 2) * (t ^ (p - 2) * t) := by ring
    _ = _ := by rw [hpow]; ring

variable {ι : Type} [Fintype ι]

def euclideanProfileFlux (p : ℝ) (hp : 1 < p) (a b : ι) (s : ℝ) : EuclideanSpace ℝ ι :=
  profileFluxFirst p hp s • EuclideanSpace.basisFun ι ℝ a +
    profileFluxSecond p hp s • EuclideanSpace.basisFun ι ℝ b

theorem flux_euclideanWaveVector (p : ℝ) (hp : 1 < p) (a b : ι) (hab : a ≠ b) (s : ℝ) :
    flux p 1 (euclideanWaveVector p hp a b s) = euclideanProfileFlux p hp a b s := by
  unfold flux
  rw [euclideanWaveVector_norm p hp a b hab s, one_mul, euclideanWaveVector,
    smul_add, smul_smul, smul_smul]
  rw [euclideanProfileFlux, profileFluxFirst_eq, profileFluxSecond_eq]

def waveAmplitude (h : ℝ) (a : ι) (x : EuclideanSpace ℝ ι) : ℝ :=
  Real.exp (waveCoordinate a x / h) / h

def waveAmplitudePower (p h : ℝ) (a : ι) (x : EuclideanSpace ℝ ι) : ℝ :=
  waveAmplitude h a x ^ (p - 1)

theorem waveAmplitude_pos (h : ℝ) (hh : 0 < h) (a : ι) (x : EuclideanSpace ℝ ι) :
    0 < waveAmplitude h a x := div_pos (Real.exp_pos _) hh

theorem flux_gradient_scaledEuclideanWave (p : ℝ) (hp : 1 < p) (h : ℝ) (hh : 0 < h)
    (a b : ι) (hab : a ≠ b) (x : EuclideanSpace ℝ ι) :
    flux p 1 (gradient (scaledEuclideanWave p hp h a b) x) =
      waveAmplitudePower p h a x • euclideanProfileFlux p hp a b (waveCoordinate b x / h) := by
  rw [gradient_scaledEuclideanWave, scaledEuclideanGradient]
  change flux p 1 (waveAmplitude h a x • euclideanWaveVector p hp a b (waveCoordinate b x / h)) = _
  rw [flux_smul_of_pos p 1 _ _ (waveAmplitude_pos h hh a x),
    flux_euclideanWaveVector p hp a b hab]
  rfl

theorem waveCoordinate_div_hasFDerivAt (i : ι) (h : ℝ) (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun y => waveCoordinate i y / h) (h⁻¹ • waveCoordinate i) x := by
  have heq : (fun y => waveCoordinate i y / h) = ⇑((h⁻¹ : ℝ) • waveCoordinate i) := by
    funext y
    change waveCoordinate i y / h = h⁻¹ * waveCoordinate i y
    ring
  rw [heq]
  exact ((h⁻¹ : ℝ) • waveCoordinate i).hasFDerivAt

theorem waveAmplitude_hasFDerivAt (h : ℝ) (a : ι) (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (waveAmplitude h a) ((waveAmplitude h a x / h) • waveCoordinate a) x := by
  have hc := waveCoordinate_div_hasFDerivAt a h x
  have he := (Real.hasDerivAt_exp (waveCoordinate a x / h)).comp_hasFDerivAt x hc
  have hd := he.const_mul h⁻¹
  convert! hd using 1
  · funext y
    simp only [waveAmplitude, Function.comp_apply]
    ring
  · ext v
    simp [waveAmplitude, smul_apply, smul_eq_mul, div_eq_mul_inv]
    ring

theorem waveAmplitudePower_hasFDerivAt (p h : ℝ) (hh : 0 < h) (a : ι)
    (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (waveAmplitudePower p h a)
      (((p - 1) / h * waveAmplitudePower p h a x) • waveCoordinate a) x := by
  have hb := waveAmplitude_hasFDerivAt h a x
  have hβ : waveAmplitude h a x ≠ 0 := (waveAmplitude_pos h hh a x).ne'
  have hmul : waveAmplitude h a x ^ (p - 2) * waveAmplitude h a x =
      waveAmplitude h a x ^ (p - 1) := by
    rw [← Real.rpow_add_one hβ]
    congr 1
    ring
  have hd := hb.rpow_const (p := p - 1) (Or.inl hβ)
  convert! hd using 1
  ext v
  simp only [waveAmplitudePower, smul_apply, smul_eq_mul,
    show p - 1 - 1 = p - 2 by ring]
  rw [← hmul]
  ring

/-- Divergence of an actual two-direction vector field is the sum of its
two actual directional derivatives. All other coordinates vanish. -/
theorem divergence_two_basis (a b : ι) (hab : a ≠ b)
    (f g : EuclideanSpace ℝ ι → ℝ) (df dg : EuclideanSpace ℝ ι →L[ℝ] ℝ)
    (x : EuclideanSpace ℝ ι) (hf : HasFDerivAt f df x) (hg : HasFDerivAt g dg x) :
    euclideanDivergence (fun y => f y • EuclideanSpace.basisFun ι ℝ a +
      g y • EuclideanSpace.basisFun ι ℝ b) x =
      df (EuclideanSpace.basisFun ι ℝ a) + dg (EuclideanSpace.basisFun ι ℝ b) := by
  classical
  have hcomponent (i : ι) :
      (fun y => (f y • EuclideanSpace.basisFun ι ℝ a +
        g y • EuclideanSpace.basisFun ι ℝ b) i) =
      (fun y => (if i = a then f y else 0) + (if i = b then g y else 0)) := by
    funext y
    by_cases hia : i = a <;> by_cases hib : i = b <;>
      simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        EuclideanSpace.basisFun_apply, hia, hib, eq_comm]
  unfold euclideanDivergence
  calc
    _ = ∑ i : ι, ((if i = a then df (EuclideanSpace.basisFun ι ℝ a) else 0) +
        (if i = b then dg (EuclideanSpace.basisFun ι ℝ b) else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hcomponent i]
      by_cases hia : i = a
      · subst i
        simpa [hab] using
          congrArg (fun L : EuclideanSpace ℝ ι →L[ℝ] ℝ => L (EuclideanSpace.basisFun ι ℝ a)) hf.fderiv
      · by_cases hib : i = b
        · subst i
          simpa [hab.symm] using
            congrArg (fun L : EuclideanSpace ℝ ι →L[ℝ] ℝ => L (EuclideanSpace.basisFun ι ℝ b)) hg.fderiv
        · simp [hia, hib]
    _ = _ := by simp [Finset.sum_add_distrib]

/-- The actual scaled wave solves the actual unweighted p-Laplace equation
in arbitrary Euclidean dimension, including every real p>1. -/
theorem scaledEuclideanWave_p_harmonic (p : ℝ) (hp : 1 < p) (h : ℝ) (hh : 0 < h)
    (a b : ι) (hab : a ≠ b) (x : EuclideanSpace ℝ ι) :
    euclideanDivergence (fun y => flux p 1 (gradient (scaledEuclideanWave p hp h a b) y)) x = 0 := by
  classical
  let fa : EuclideanSpace ℝ ι → ℝ := fun y => waveAmplitudePower p h a y *
    profileFluxFirst p hp (waveCoordinate b y / h)
  let fb : EuclideanSpace ℝ ι → ℝ := fun y => waveAmplitudePower p h a y *
    profileFluxSecond p hp (waveCoordinate b y / h)
  have hfun : (fun y => flux p 1 (gradient (scaledEuclideanWave p hp h a b) y)) =
      (fun y => fa y • EuclideanSpace.basisFun ι ℝ a + fb y • EuclideanSpace.basisFun ι ℝ b) := by
    funext y
    rw [flux_gradient_scaledEuclideanWave p hp h hh a b hab y, euclideanProfileFlux,
      smul_add, smul_smul, smul_smul]
  have hc := waveAmplitudePower_hasFDerivAt p h hh a x
  have hs := waveCoordinate_div_hasFDerivAt b h x
  have hfirst := (profileFluxFirst_hasDerivAt_cell p hp (waveCoordinate b x / h)).comp_hasFDerivAt x hs
  have hsecond := (profileFluxSecond_hasDerivAt p hp (waveCoordinate b x / h)).comp_hasFDerivAt x hs
  have hfa := hc.mul hfirst
  have hfb := hc.mul hsecond
  change HasFDerivAt fa _ x at hfa
  change HasFDerivAt fb _ x at hfb
  rw [hfun, divergence_two_basis a b hab fa fb _ _ x hfa hfb]
  simp [add_apply, smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply, hab, hab.symm]
  <;> ring

end

end WeightedCalderon.Profile
