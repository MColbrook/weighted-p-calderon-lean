module

public import ApproximationCellLinearization

/-!
# Actual residual variation under a coupled amplitude/phase/profile update

The residual difference is factored by h^(n+1), using actual flux-field
linearity and the previously constructed nonlinear flux remainder. Its
leading value is the literal cell operator plus the source transport.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open scoped InnerProductSpace ContDiff

noncomputable section

variable {ι : Type} [Fintype ι]

def fluxResidualFamily (p : ℝ) (a b : ι) (logWeight : EuclideanSpace ℝ ι → ℝ)
    (ell theta : EuclideanSpace ℝ ι × ℝ → ℝ)
    (F : (EuclideanSpace ℝ ι × ℝ) × ℝ → EuclideanSpace ℝ ι)
    (z : (EuclideanSpace ℝ ι × ℝ) × ℝ) : ℝ :=
  fluxFieldResidual p z.2 a b logWeight (amplitudeFamilyAt ell z.2) (amplitudeFamilyAt theta z.2)
    (fun q => F (q, z.2)) z.1

theorem fluxResidualFamily_contDiff (p : ℝ) (a b : ι) (logWeight : EuclideanSpace ℝ ι → ℝ)
    (ell theta : EuclideanSpace ℝ ι × ℝ → ℝ)
    (F : (EuclideanSpace ℝ ι × ℝ) × ℝ → EuclideanSpace ℝ ι)
    (hlog : ContDiff ℝ ∞ logWeight) (hell : ContDiff ℝ ∞ ell)
    (htheta : ContDiff ℝ ∞ theta) (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fluxResidualFamily p a b logWeight ell theta F) := by
  classical
  have hD := Parametric.partialFirst_contDiff F hF
  have heq : fluxResidualFamily p a b logWeight ell theta F =
      fun z => fluxFieldResidualJet p z.2 a b logWeight (amplitudeFamilyAt ell z.2)
        (amplitudeFamilyAt theta z.2) z.1 (F z) (Parametric.partialFirst F z) := by
    funext z
    have hslice := Parametric.partialFirst_hasFDerivAt F hF z.1 z.2
    unfold fluxResidualFamily
    rw [fluxFieldResidual_eq_jet _ _ _ _ _ _ _ _ _ hslice.differentiableAt, hslice.fderiv]
  have hfast : ContDiff ℝ ∞ (fun z : (EuclideanSpace ℝ ι × ℝ) × ℝ =>
      Parametric.partialFirst F z (0, 1)) := hD.clm_apply contDiff_const
  have hcoord (i : ι) : ContDiff ℝ ∞ (fun z : (EuclideanSpace ℝ ι × ℝ) × ℝ =>
      Parametric.partialFirst F z (EuclideanSpace.basisFun ι ℝ i, 0) i) := by
    have hdir : ContDiff ℝ ∞ (fun _ : (EuclideanSpace ℝ ι × ℝ) × ℝ =>
        (EuclideanSpace.basisFun ι ℝ i, (0 : ℝ))) := contDiff_const
    convert! (waveCoordinate i).contDiff.comp (hD.clm_apply hdir) using 1
    funext z
    simp
  have htrace : ContDiff ℝ ∞ (fun z : (EuclideanSpace ℝ ι × ℝ) × ℝ =>
      ∑ i : ι, Parametric.partialFirst F z (EuclideanSpace.basisFun ι ℝ i, 0) i) := by
    have hsum (S : Finset ι) : ContDiff ℝ ∞ (fun z : (EuclideanSpace ℝ ι × ℝ) × ℝ =>
        ∑ i ∈ S, Parametric.partialFirst F z (EuclideanSpace.basisFun ι ℝ i, 0) i) := by
      induction S using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using (contDiff_const : ContDiff ℝ ∞ (fun _ : (EuclideanSpace ℝ ι × ℝ) × ℝ => (0 : ℝ)))
      | @insert i S hi ih => simpa only [Finset.sum_insert hi] using (hcoord i).add ih
    exact hsum Finset.univ
  have he := amplitudeGradient_family_contDiff ell hell
  have ht := amplitudeGradient_family_contDiff theta htheta
  have hl : ContDiff ℝ ∞ (fun z : (EuclideanSpace ℝ ι × ℝ) × ℝ => gradient logWeight z.1.1) :=
    (gradient_contDiff logWeight hlog).comp contDiff_fst.fst
  have hc : ContDiff ℝ ∞ (fun _ : (EuclideanSpace ℝ ι × ℝ) × ℝ => p - 1) := contDiff_const
  have hbase : ContDiff ℝ ∞ (fun _ : (EuclideanSpace ℝ ι × ℝ) × ℝ =>
      (p - 1) • EuclideanSpace.basisFun ι ℝ a) := contDiff_const
  have hA : ContDiff ℝ ∞ (fun z : (EuclideanSpace ℝ ι × ℝ) × ℝ =>
      (p - 1) • EuclideanSpace.basisFun ι ℝ a + z.2 •
        (gradient logWeight z.1.1 + (p - 1) • gradient (amplitudeFamilyAt ell z.2) z.1.1)) := by
    convert! hbase.add (contDiff_snd.smul (hl.add (hc.smul he))) using 1
  have hb : ContDiff ℝ ∞ (fun _ : (EuclideanSpace ℝ ι × ℝ) × ℝ =>
      EuclideanSpace.basisFun ι ℝ b) := contDiff_const
  rw [heq]
  convert! (((hA.inner ℝ hF).add (hb.inner ℝ hfast)).add (contDiff_snd.mul htrace)).add
    (contDiff_snd.mul (ht.inner ℝ hfast)) using 1

def pairFluxCorrection (p : ℝ) (e t : EuclideanSpace ℝ ι → ℝ)
    (F : EuclideanSpace ℝ ι × ℝ → EuclideanSpace ℝ ι) (z : EuclideanSpace ℝ ι × ℝ) : ℝ :=
  (p - 1) * ⟪gradient e z.1, F z⟫_ℝ + ⟪gradient t z.1, fastVectorDerivative F z⟫_ℝ

def pairFluxCorrectionFamily (p : ℝ) (e t : EuclideanSpace ℝ ι → ℝ)
    (F : (EuclideanSpace ℝ ι × ℝ) × ℝ → EuclideanSpace ℝ ι) (z : (EuclideanSpace ℝ ι × ℝ) × ℝ) : ℝ :=
  pairFluxCorrection p e t (fun q => F (q, z.2)) z.1

theorem pairFluxCorrectionFamily_contDiff (p : ℝ) (e t : EuclideanSpace ℝ ι → ℝ)
    (F : (EuclideanSpace ℝ ι × ℝ) × ℝ → EuclideanSpace ℝ ι)
    (he : ContDiff ℝ ∞ e) (ht : ContDiff ℝ ∞ t) (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (pairFluxCorrectionFamily p e t F) := by
  have hD := Parametric.partialFirst_contDiff F hF
  have hfast : ContDiff ℝ ∞ (fun z : (EuclideanSpace ℝ ι × ℝ) × ℝ =>
      Parametric.partialFirst F z (0, 1)) := hD.clm_apply contDiff_const
  have heq : pairFluxCorrectionFamily p e t F = fun z =>
      (p - 1) * ⟪gradient e z.1.1, F z⟫_ℝ +
        ⟪gradient t z.1.1, Parametric.partialFirst F z (0, 1)⟫_ℝ := by
    funext z
    have hslice : HasFDerivAt (fun q => F (q, z.2)) (Parametric.partialFirst F z) z.1 := by
      convert! Parametric.partialFirst_hasFDerivAt F hF z.1 z.2 using 1
    have hfast := (hasDerivAt_fastSlice (fun q => F (q, z.2)) z.1.1 z.1.2 hslice.differentiableAt).deriv
    rw [hslice.fderiv] at hfast
    unfold pairFluxCorrectionFamily pairFluxCorrection fastVectorDerivative
    rw [hfast]
  have heg : ContDiff ℝ ∞ (fun z : (EuclideanSpace ℝ ι × ℝ) × ℝ => gradient e z.1.1) :=
    (gradient_contDiff e he).comp contDiff_fst.fst
  have htg : ContDiff ℝ ∞ (fun z : (EuclideanSpace ℝ ι × ℝ) × ℝ => gradient t z.1.1) :=
    (gradient_contDiff t ht).comp contDiff_fst.fst
  have hc : ContDiff ℝ ∞ (fun _ : (EuclideanSpace ℝ ι × ℝ) × ℝ => p - 1) := contDiff_const
  rw [heq]
  convert! (hc.mul (heg.inner ℝ hF)).add (htg.inner ℝ hfast) using 1

theorem fluxFieldResidual_amplitudeUpdate (p h : ℝ) (n : ℕ) (a b : ι)
    (logWeight : EuclideanSpace ℝ ι → ℝ) (ell theta : EuclideanSpace ℝ ι × ℝ → ℝ)
    (e t : EuclideanSpace ℝ ι → ℝ) (F : EuclideanSpace ℝ ι × ℝ → EuclideanSpace ℝ ι)
    (hell : ContDiff ℝ ∞ ell) (htheta : ContDiff ℝ ∞ theta)
    (he : ContDiff ℝ ∞ e) (ht : ContDiff ℝ ∞ t) (z : EuclideanSpace ℝ ι × ℝ) :
    fluxFieldResidual p h a b logWeight
      (amplitudeFamilyAt (amplitudePerturbation n ell e) h)
      (amplitudeFamilyAt (amplitudePerturbation n theta t) h) F z =
      fluxFieldResidual p h a b logWeight (amplitudeFamilyAt ell h) (amplitudeFamilyAt theta h) F z +
        h ^ (n + 1) * pairFluxCorrection p e t F z := by
  unfold fluxFieldResidual pairFluxCorrection
  rw [gradient_amplitudePerturbationAt n ell e hell he,
    gradient_amplitudePerturbationAt n theta t htheta ht]
  simp [inner_add_left, inner_smul_left, pow_succ]
  <;> ring

def updatedFluxFamily (J : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (n : ℕ) (a b : ι)
    (ell theta : EuclideanSpace ℝ ι × ℝ → ℝ) (W : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (e t : EuclideanSpace ℝ ι → ℝ) (v : EuclideanSpace ℝ ι × ℝ → ℝ)
    (z : (EuclideanSpace ℝ ι × ℝ) × ℝ) : EuclideanSpace ℝ ι :=
  J (normalizedGradientFamily a b (amplitudePerturbation n ell e) (amplitudePerturbation n theta t)
    (profilePerturbation n W v) z)

theorem updatedFluxFamily_contDiff (J : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hJ : ContDiff ℝ ∞ J) (n : ℕ) (a b : ι)
    (ell theta : EuclideanSpace ℝ ι × ℝ → ℝ) (W : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (e t : EuclideanSpace ℝ ι → ℝ) (v : EuclideanSpace ℝ ι × ℝ → ℝ)
    (hell : ContDiff ℝ ∞ ell) (htheta : ContDiff ℝ ∞ theta) (hW : ContDiff ℝ ∞ W)
    (he : ContDiff ℝ ∞ e) (ht : ContDiff ℝ ∞ t) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (updatedFluxFamily J n a b ell theta W e t v) := by
  convert! hJ.comp (normalizedGradientFamily_contDiff a b _ _ _
    (amplitudePerturbation_contDiff n ell e hell he) (amplitudePerturbation_contDiff n theta t htheta ht)
    (profilePerturbation_contDiff n W v hW hv)) using 1

def residualPerturbationField (J : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (p : ℝ) (n : ℕ) (a b : ι) (logWeight : EuclideanSpace ℝ ι → ℝ)
    (ell theta : EuclideanSpace ℝ ι × ℝ → ℝ) (W : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (e t : EuclideanSpace ℝ ι → ℝ) (v : EuclideanSpace ℝ ι × ℝ → ℝ)
    (z : (EuclideanSpace ℝ ι × ℝ) × ℝ) : ℝ :=
  fluxResidualFamily p a b logWeight ell theta (fluxPerturbationField J n a b ell theta W e t v) z +
    pairFluxCorrectionFamily p e t (updatedFluxFamily J n a b ell theta W e t v) z

theorem residualPerturbationField_contDiff (J : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hJ : ContDiff ℝ ∞ J) (p : ℝ) (n : ℕ) (a b : ι) (logWeight : EuclideanSpace ℝ ι → ℝ)
    (ell theta : EuclideanSpace ℝ ι × ℝ → ℝ) (W : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (e t : EuclideanSpace ℝ ι → ℝ) (v : EuclideanSpace ℝ ι × ℝ → ℝ)
    (hlog : ContDiff ℝ ∞ logWeight) (hell : ContDiff ℝ ∞ ell) (htheta : ContDiff ℝ ∞ theta)
    (hW : ContDiff ℝ ∞ W) (he : ContDiff ℝ ∞ e) (ht : ContDiff ℝ ∞ t) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (residualPerturbationField J p n a b logWeight ell theta W e t v) := by
  convert! (fluxResidualFamily_contDiff p a b logWeight ell theta _ hlog hell htheta
    (fluxPerturbationField_contDiff J hJ n a b ell theta W e t v hell htheta hW he ht hv)).add
    (pairFluxCorrectionFamily_contDiff p e t _ he ht
      (updatedFluxFamily_contDiff J hJ n a b ell theta W e t v hell htheta hW he ht hv)) using 1

theorem residualFamily_perturbation_factor (J : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hJ : ContDiff ℝ ∞ J) (p : ℝ) (n : ℕ) (a b : ι) (logWeight : EuclideanSpace ℝ ι → ℝ)
    (ell theta : EuclideanSpace ℝ ι × ℝ → ℝ) (W : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (e t : EuclideanSpace ℝ ι → ℝ) (v : EuclideanSpace ℝ ι × ℝ → ℝ)
    (hell : ContDiff ℝ ∞ ell) (htheta : ContDiff ℝ ∞ theta) (hW : ContDiff ℝ ∞ W)
    (he : ContDiff ℝ ∞ e) (ht : ContDiff ℝ ∞ t) (hv : ContDiff ℝ ∞ v)
    (z : (EuclideanSpace ℝ ι × ℝ) × ℝ) :
    residualFamily J p a b logWeight (amplitudePerturbation n ell e) (amplitudePerturbation n theta t)
        (profilePerturbation n W v) z - residualFamily J p a b logWeight ell theta W z =
      z.2 ^ (n + 1) * residualPerturbationField J p n a b logWeight ell theta W e t v z := by
  let F : EuclideanSpace ℝ ι × ℝ → EuclideanSpace ℝ ι :=
    fun q => J (normalizedGradientFamily a b ell theta W (q, z.2))
  let R : EuclideanSpace ℝ ι × ℝ → EuclideanSpace ℝ ι :=
    fun q => fluxPerturbationField J n a b ell theta W e t v (q, z.2)
  let Fnew : EuclideanSpace ℝ ι × ℝ → EuclideanSpace ℝ ι :=
    fun q => updatedFluxFamily J n a b ell theta W e t v (q, z.2)
  have hFall : ContDiff ℝ ∞ (fun q => J (normalizedGradientFamily a b ell theta W q)) := by
    convert! hJ.comp (normalizedGradientFamily_contDiff a b ell theta W hell htheta hW) using 1
  have hRall := fluxPerturbationField_contDiff J hJ n a b ell theta W e t v hell htheta hW he ht hv
  have hF : DifferentiableAt ℝ F z.1 :=
    (Parametric.partialFirst_hasFDerivAt _ hFall z.1 z.2).differentiableAt
  have hR : DifferentiableAt ℝ R z.1 :=
    (Parametric.partialFirst_hasFDerivAt _ hRall z.1 z.2).differentiableAt
  have hfun : Fnew = fun q => F q + z.2 ^ (n + 1) • R q := by
    funext q
    have h := normalizedFluxFamily_perturbation J hJ n a b ell theta W e t v
      hell htheta hW he ht hv (q, z.2)
    exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
  have hlin : fluxFieldResidual p z.2 a b logWeight (amplitudeFamilyAt ell z.2)
      (amplitudeFamilyAt theta z.2) Fnew z.1 =
      fluxFieldResidual p z.2 a b logWeight (amplitudeFamilyAt ell z.2)
        (amplitudeFamilyAt theta z.2) F z.1 + z.2 ^ (n + 1) *
      fluxFieldResidual p z.2 a b logWeight (amplitudeFamilyAt ell z.2)
        (amplitudeFamilyAt theta z.2) R z.1 := by
    have hscaled : DifferentiableAt ℝ (fun q => z.2 ^ (n + 1) • R q) z.1 := by
      convert! hR.const_smul (z.2 ^ (n + 1)) using 1
    rw [hfun, fluxFieldResidual_add p z.2 a b logWeight (amplitudeFamilyAt ell z.2)
      (amplitudeFamilyAt theta z.2) F (fun q => z.2 ^ (n + 1) • R q) z.1 hF hscaled,
      fluxFieldResidual_const_smul p z.2 (z.2 ^ (n + 1)) a b logWeight
        (amplitudeFamilyAt ell z.2) (amplitudeFamilyAt theta z.2) R z.1 hR]
  change fluxFieldResidual p z.2 a b logWeight
      (amplitudeFamilyAt (amplitudePerturbation n ell e) z.2)
      (amplitudeFamilyAt (amplitudePerturbation n theta t) z.2) Fnew z.1 -
      fluxFieldResidual p z.2 a b logWeight (amplitudeFamilyAt ell z.2)
        (amplitudeFamilyAt theta z.2) F z.1 =
    z.2 ^ (n + 1) * (fluxFieldResidual p z.2 a b logWeight (amplitudeFamilyAt ell z.2)
      (amplitudeFamilyAt theta z.2) R z.1 + pairFluxCorrection p e t Fnew z.1)
  rw [fluxFieldResidual_amplitudeUpdate p z.2 n a b logWeight ell theta e t Fnew
    hell htheta he ht z.1, hlin]
  ring

theorem fluxFieldResidual_zero (p : ℝ) (a b : ι)
    (logWeight ell theta : EuclideanSpace ℝ ι → ℝ)
    (F : EuclideanSpace ℝ ι × ℝ → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) (s : ℝ) (hF : DifferentiableAt ℝ F (x, s)) :
    fluxFieldResidual p 0 a b logWeight ell theta F (x, s) =
      (p - 1) * F (x, s) a + deriv (fun r => F (x, r) b) s := by
  have hD := hasDerivAt_fastSlice F x s hF
  have hc : HasDerivAt (fun r => F (x, r) b) (fderiv ℝ F (x, s) (0, 1) b) s := by
    convert! (waveCoordinate b).hasFDerivAt.comp_hasDerivAt s hD using 1 <;> simp [Function.comp_def]
  unfold fluxFieldResidual fastVectorDerivative
  rw [hD.deriv, hc.deriv]
  simp [inner_smul_left, EuclideanSpace.basisFun_inner]

theorem euclideanProfileFlux_hasDerivAt (p : ℝ) (hp : 1 < p) (a b : ι) (s : ℝ) :
    HasDerivAt (euclideanProfileFlux p hp a b)
      (deriv (profileFluxFirst p hp) s • EuclideanSpace.basisFun ι ℝ a +
        deriv (profileFluxSecond p hp) s • EuclideanSpace.basisFun ι ℝ b) s := by
  convert! (((profileFluxFirst_contDiff p hp).differentiable (by simp) s).hasDerivAt.smul_const
    (EuclideanSpace.basisFun ι ℝ a)).add
    (((profileFluxSecond_contDiff p hp).differentiable (by simp) s).hasDerivAt.smul_const
      (EuclideanSpace.basisFun ι ℝ b)) using 1

theorem pairFluxCorrection_profile (p : ℝ) (hp : 1 < p) (a b : ι)
    (e t : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) (s : ℝ) :
    pairFluxCorrection p e t (fun q => euclideanProfileFlux p hp a b q.2) (x, s) =
      (p - 1) * (coordinateDerivative a e x * profileFluxFirst p hp s +
        coordinateDerivative b e x * profileFluxSecond p hp s) +
      coordinateDerivative a t x * deriv (profileFluxFirst p hp) s +
      coordinateDerivative b t x * deriv (profileFluxSecond p hp) s := by
  change (p - 1) * ⟪gradient e x, euclideanProfileFlux p hp a b s⟫_ℝ +
      ⟪gradient t x, deriv (euclideanProfileFlux p hp a b) s⟫_ℝ = _
  rw [(euclideanProfileFlux_hasDerivAt p hp a b s).deriv]
  unfold euclideanProfileFlux
  simp only [inner_add_right, inner_smul_right, EuclideanSpace.inner_basisFun_real,
    gradient_apply_eq_coordinateDerivative]
  ring

theorem residualPerturbationField_zero (J : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hJ : ContDiff ℝ ∞ J) (p : ℝ) (hp : 1 < p) (n : ℕ) (a b : ι) (hab : a ≠ b)
    (logWeight : EuclideanSpace ℝ ι → ℝ)
    (ell theta : EuclideanSpace ℝ ι × ℝ → ℝ) (W : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (e t : EuclideanSpace ℝ ι → ℝ) (v : EuclideanSpace ℝ ι × ℝ → ℝ)
    (hell : ContDiff ℝ ∞ ell) (htheta : ContDiff ℝ ∞ theta) (hW : ContDiff ℝ ∞ W)
    (he : ContDiff ℝ ∞ e) (ht : ContDiff ℝ ∞ t) (hv : ContDiff ℝ ∞ v)
    (hW0 : profileFamilyAt W 0 = leadingProfile p hp)
    (hJq : ∀ s, J (euclideanWaveVector p hp a b s) = flux p 1 (euclideanWaveVector p hp a b s))
    (hDJq : ∀ s, fderiv ℝ J (euclideanWaveVector p hp a b s) = fluxDerivative p 1 (euclideanWaveVector p hp a b s))
    (x : EuclideanSpace ℝ ι) (s : ℝ) :
    residualPerturbationField J p n a b logWeight ell theta W e t v ((x, s), 0) =
      cellOperator p hp (fun r => v (x, r)) s +
        transportResidual p hp (fun _ => 0) (coordinateDerivative a e x) (coordinateDerivative b e x)
          (coordinateDerivative a t x) (coordinateDerivative b t x) s := by
  have hR := fluxPerturbationField_contDiff J hJ n a b ell theta W e t v hell htheta hW he ht hv
  have hR0 : DifferentiableAt ℝ (fun q => fluxPerturbationField J n a b ell theta W e t v (q, 0)) (x, s) :=
    (Parametric.partialFirst_hasFDerivAt _ hR (x, s) 0).differentiableAt
  have hnew0 : (fun q => updatedFluxFamily J n a b ell theta W e t v (q, 0)) =
      fun q => euclideanProfileFlux p hp a b q.2 := by
    funext q
    unfold updatedFluxFamily
    rw [normalizedGradientFamily_zero_of_leading p hp a b _ _ _
      ((profilePerturbation_at_zero n W v).trans hW0), hJq, flux_euclideanWaveVector p hp a b hab]
  unfold residualPerturbationField fluxResidualFamily pairFluxCorrectionFamily
  rw [fluxFieldResidual_zero p a b logWeight _ _ _ x s hR0, hnew0,
    pairFluxCorrection_profile p hp a b e t x s]
  convert! fluxPerturbationField_leading_cell J p hp n a b hab ell theta W e t v hv hW0 hDJq x s using 1 <;> ring

end

end WeightedCalderon.Profile
