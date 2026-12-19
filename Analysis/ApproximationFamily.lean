module

public import ApproximationResidual
public import SmoothPerturbation
public import SmoothFlux
public import ProfileTensorEmbedding

/-!
# Actual residual operators for smooth parameter families

The operator is linear in an actual flux field and its derivatives.
Its equivalent jet expression is proved from the chain rules, allowing
genuine smooth h-families and the checked integral Taylor calculus to be
used in the nonlinear finite approximation recursion.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open scoped InnerProductSpace ContDiff

noncomputable section

variable {ι : Type} [Fintype ι]

def fluxFieldResidual (p h : ℝ) (a b : ι)
    (logWeight ell theta : EuclideanSpace ℝ ι → ℝ)
    (F : EuclideanSpace ℝ ι × ℝ → EuclideanSpace ℝ ι) (z : EuclideanSpace ℝ ι × ℝ) : ℝ :=
  ⟪(p - 1) • EuclideanSpace.basisFun ι ℝ a +
      h • (gradient logWeight z.1 + (p - 1) • gradient ell z.1), F z⟫_ℝ +
  ⟪EuclideanSpace.basisFun ι ℝ b, fastVectorDerivative F z⟫_ℝ +
  h * euclideanDivergence (fun x => F (x, z.2)) z.1 +
  h * ⟪gradient theta z.1, fastVectorDerivative F z⟫_ℝ

def independentNonlinearOperator (J : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (p h : ℝ) (a b : ι) (logWeight ell theta : EuclideanSpace ℝ ι → ℝ)
    (W : EuclideanSpace ℝ ι × ℝ → ℝ) : EuclideanSpace ℝ ι × ℝ → ℝ :=
  fluxFieldResidual p h a b logWeight ell theta
    (fun z => J (normalizedApproximationGradient h a b ell theta W z))

theorem independentNonlinearOperator_flux (p h : ℝ) (a b : ι)
    (logWeight ell theta : EuclideanSpace ℝ ι → ℝ) (W : EuclideanSpace ℝ ι × ℝ → ℝ) :
    independentNonlinearOperator (flux p 1) p h a b logWeight ell theta W =
      independentApproximationResidual p h a b logWeight ell theta W := rfl

def fluxFieldResidualJet (p h : ℝ) (a b : ι)
    (logWeight ell theta : EuclideanSpace ℝ ι → ℝ) (z : EuclideanSpace ℝ ι × ℝ)
    (v : EuclideanSpace ℝ ι) (D : EuclideanSpace ℝ ι × ℝ →L[ℝ] EuclideanSpace ℝ ι) : ℝ :=
  ⟪(p - 1) • EuclideanSpace.basisFun ι ℝ a +
      h • (gradient logWeight z.1 + (p - 1) • gradient ell z.1), v⟫_ℝ +
  ⟪EuclideanSpace.basisFun ι ℝ b, D (0, 1)⟫_ℝ +
  h * (∑ i : ι, D (EuclideanSpace.basisFun ι ℝ i, 0) i) +
  h * ⟪gradient theta z.1, D (0, 1)⟫_ℝ

/-- The literal differential residual depends precisely on the actual
value and actual Fréchet derivative of the flux field. -/
theorem fluxFieldResidual_eq_jet (p h : ℝ) (a b : ι)
    (logWeight ell theta : EuclideanSpace ℝ ι → ℝ)
    (F : EuclideanSpace ℝ ι × ℝ → EuclideanSpace ℝ ι) (z : EuclideanSpace ℝ ι × ℝ)
    (hF : DifferentiableAt ℝ F z) :
    fluxFieldResidual p h a b logWeight ell theta F z =
      fluxFieldResidualJet p h a b logWeight ell theta z (F z) (fderiv ℝ F z) := by
  have hslow := hasFDerivAt_slowSlice F z.1 z.2 hF
  have hdiv : euclideanDivergence (fun x => F (x, z.2)) z.1 =
      ∑ i : ι, fderiv ℝ F z (EuclideanSpace.basisFun ι ℝ i, 0) i := by
    unfold euclideanDivergence
    apply Finset.sum_congr rfl
    intro i _
    rw [fderiv_component _ z.1 hslow.differentiableAt i, hslow.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, waveCoordinate_apply]
  unfold fluxFieldResidual fluxFieldResidualJet fastVectorDerivative
  rw [(hasDerivAt_fastSlice F z.1 z.2 hF).deriv, hdiv]

theorem fluxFieldResidual_congr_of_eventuallyEq (p h : ℝ) (a b : ι)
    (logWeight ell theta : EuclideanSpace ℝ ι → ℝ)
    (F H : EuclideanSpace ℝ ι × ℝ → EuclideanSpace ℝ ι) (z : EuclideanSpace ℝ ι × ℝ)
    (hF : DifferentiableAt ℝ F z) (hH : DifferentiableAt ℝ H z)
    (heq : F =ᶠ[nhds z] H) :
    fluxFieldResidual p h a b logWeight ell theta F z =
      fluxFieldResidual p h a b logWeight ell theta H z := by
  rw [fluxFieldResidual_eq_jet _ _ _ _ _ _ _ _ _ hF,
    fluxFieldResidual_eq_jet _ _ _ _ _ _ _ _ _ hH, heq.eq_of_nhds, heq.fderiv_eq]

/-- A proved smooth regularization changes no actual residual at any
point whose normalized gradient lies strictly outside its cutoff radius.
Equality of the required derivatives follows from local equality of the
actual composed flux fields. -/
theorem independentNonlinearOperator_regularization_eq
    (J : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hJ : ContDiff ℝ ∞ J)
    (p c : ℝ) (hc : 0 < c) (hagree : ∀ v, c ≤ ‖v‖ → J v = flux p 1 v)
    (h : ℝ) (a b : ι) (logWeight ell theta : EuclideanSpace ℝ ι → ℝ)
    (W : EuclideanSpace ℝ ι × ℝ → ℝ) (hell : ContDiff ℝ ∞ ell)
    (htheta : ContDiff ℝ ∞ theta) (hW : ContDiff ℝ ∞ W) (z : EuclideanSpace ℝ ι × ℝ)
    (hnorm : c < ‖normalizedApproximationGradient h a b ell theta W z‖) :
    independentNonlinearOperator J p h a b logWeight ell theta W z =
      independentApproximationResidual p h a b logWeight ell theta W z := by
  let G := normalizedApproximationGradient h a b ell theta W
  have hG := normalizedApproximationGradient_contDiff h a b ell theta W hell htheta hW
  have hJF : DifferentiableAt ℝ (fun y => J (G y)) z := by
    convert! (hJ.differentiable (by simp) (G z)).comp z (hG.differentiable (by simp) z) using 1
  have hne : G z ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (lt_trans hc hnorm))
  have hFF : DifferentiableAt ℝ (normalizedApproximationFlux p h a b ell theta W) z :=
    normalizedApproximationFlux_differentiableAt p h a b ell theta W hell htheta hW z hne
  have heq : (fun y => J (G y)) =ᶠ[nhds z] normalizedApproximationFlux p h a b ell theta W := by
    filter_upwards [(isOpen_lt continuous_const hG.continuous.norm).mem_nhds hnorm] with y hy
    exact hagree (G y) (le_of_lt hy)
  exact fluxFieldResidual_congr_of_eventuallyEq p h a b logWeight ell theta _ _ z hJF hFF heq

theorem fluxFieldResidual_add (p h : ℝ) (a b : ι)
    (logWeight ell theta : EuclideanSpace ℝ ι → ℝ)
    (F H : EuclideanSpace ℝ ι × ℝ → EuclideanSpace ℝ ι) (z : EuclideanSpace ℝ ι × ℝ)
    (hF : DifferentiableAt ℝ F z) (hH : DifferentiableAt ℝ H z) :
    fluxFieldResidual p h a b logWeight ell theta (fun y => F y + H y) z =
      fluxFieldResidual p h a b logWeight ell theta F z +
        fluxFieldResidual p h a b logWeight ell theta H z := by
  have hFH : DifferentiableAt ℝ (fun y => F y + H y) z := by convert! hF.add hH using 1
  have hD : fderiv ℝ (fun y => F y + H y) z = fderiv ℝ F z + fderiv ℝ H z := by
    convert! (hF.hasFDerivAt.add hH.hasFDerivAt).fderiv using 1
  rw [fluxFieldResidual_eq_jet _ _ _ _ _ _ _ _ _ hFH,
    fluxFieldResidual_eq_jet _ _ _ _ _ _ _ _ _ hF,
    fluxFieldResidual_eq_jet _ _ _ _ _ _ _ _ _ hH, hD]
  unfold fluxFieldResidualJet
  simp only [add_apply, PiLp.add_apply, inner_add_right, Finset.sum_add_distrib, mul_add]
  ring

theorem fluxFieldResidual_const_smul (p h c : ℝ) (a b : ι)
    (logWeight ell theta : EuclideanSpace ℝ ι → ℝ)
    (F : EuclideanSpace ℝ ι × ℝ → EuclideanSpace ℝ ι) (z : EuclideanSpace ℝ ι × ℝ)
    (hF : DifferentiableAt ℝ F z) :
    fluxFieldResidual p h a b logWeight ell theta (fun y => c • F y) z =
      c * fluxFieldResidual p h a b logWeight ell theta F z := by
  have hcF : DifferentiableAt ℝ (fun y => c • F y) z := by convert! hF.const_smul c using 1
  have hD : fderiv ℝ (fun y => c • F y) z = c • fderiv ℝ F z := by
    convert! (hF.hasFDerivAt.const_smul c).fderiv using 1
  rw [fluxFieldResidual_eq_jet _ _ _ _ _ _ _ _ _ hcF,
    fluxFieldResidual_eq_jet _ _ _ _ _ _ _ _ _ hF, hD]
  unfold fluxFieldResidualJet
  simp only [smul_apply, PiLp.smul_apply, smul_eq_mul, inner_smul_right]
  rw [← Finset.mul_sum]
  ring

def amplitudeFamilyAt (ell : EuclideanSpace ℝ ι × ℝ → ℝ) (h : ℝ) : EuclideanSpace ℝ ι → ℝ :=
  fun x => ell (x, h)

def profileFamilyAt (W : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ) (h : ℝ) :
    EuclideanSpace ℝ ι × ℝ → ℝ := fun z => W (z, h)

def normalizedGradientFamily (a b : ι) (ell theta : EuclideanSpace ℝ ι × ℝ → ℝ)
    (W : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ) (z : (EuclideanSpace ℝ ι × ℝ) × ℝ) : EuclideanSpace ℝ ι :=
  normalizedApproximationGradient z.2 a b (amplitudeFamilyAt ell z.2) (amplitudeFamilyAt theta z.2)
    (profileFamilyAt W z.2) z.1

theorem fastProfileDerivative_family_contDiff (W : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (hW : ContDiff ℝ ∞ W) :
    ContDiff ℝ ∞ (fun z : (EuclideanSpace ℝ ι × ℝ) × ℝ =>
      fastProfileDerivative (profileFamilyAt W z.2) z.1) := by
  have heq : (fun z : (EuclideanSpace ℝ ι × ℝ) × ℝ =>
      fastProfileDerivative (profileFamilyAt W z.2) z.1) =
      (fun z => Parametric.partialFirst W z (0, 1)) := by
    funext z
    have hslice : HasFDerivAt (profileFamilyAt W z.2) (Parametric.partialFirst W z) z.1 := by
      convert! Parametric.partialFirst_hasFDerivAt W hW z.1 z.2 using 1
    have hf := (hasDerivAt_fastSlice (profileFamilyAt W z.2) z.1.1 z.1.2 hslice.differentiableAt).deriv
    rw [hslice.fderiv] at hf
    exact hf
  rw [heq]
  exact (Parametric.partialFirst_contDiff W hW).clm_apply contDiff_const

theorem slowProfileGradient_family_contDiff (W : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (hW : ContDiff ℝ ∞ W) :
    ContDiff ℝ ∞ (fun z : (EuclideanSpace ℝ ι × ℝ) × ℝ =>
      slowProfileGradient (profileFamilyAt W z.2) z.1) := by
  have heq : (fun z : (EuclideanSpace ℝ ι × ℝ) × ℝ =>
      slowProfileGradient (profileFamilyAt W z.2) z.1) =
      (fun z => (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm
        ((Parametric.partialFirst W z).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ ι) ℝ))) := by
    funext z
    have hslice : HasFDerivAt (profileFamilyAt W z.2) (Parametric.partialFirst W z) z.1 := by
      convert! Parametric.partialFirst_hasFDerivAt W hW z.1 z.2 using 1
    unfold slowProfileGradient gradient
    rw [(hasFDerivAt_slowSlice (profileFamilyAt W z.2) z.1.1 z.1.2 hslice.differentiableAt).fderiv,
      hslice.fderiv]
  rw [heq]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.contDiff.comp
    ((Parametric.partialFirst_contDiff W hW).clm_comp contDiff_const)

theorem amplitudeGradient_family_contDiff (ell : EuclideanSpace ℝ ι × ℝ → ℝ)
    (hell : ContDiff ℝ ∞ ell) :
    ContDiff ℝ ∞ (fun z : (EuclideanSpace ℝ ι × ℝ) × ℝ => gradient (amplitudeFamilyAt ell z.2) z.1.1) := by
  convert! (slowProfileGradient_contDiff ell hell).comp
    (contDiff_fst.fst.prodMk contDiff_snd) using 1

/-- Genuine joint smoothness of G in the slow variables, periodic fast
variable, and small parameter, for arbitrary smooth input families. -/
theorem normalizedGradientFamily_contDiff (a b : ι)
    (ell theta : EuclideanSpace ℝ ι × ℝ → ℝ) (W : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (hell : ContDiff ℝ ∞ ell) (htheta : ContDiff ℝ ∞ theta) (hW : ContDiff ℝ ∞ W) :
    ContDiff ℝ ∞ (normalizedGradientFamily a b ell theta W) := by
  have hs := fastProfileDerivative_family_contDiff W hW
  have hg := slowProfileGradient_family_contDiff W hW
  have he := amplitudeGradient_family_contDiff ell hell
  have ht := amplitudeGradient_family_contDiff theta htheta
  have ha : ContDiff ℝ ∞ (fun z : (EuclideanSpace ℝ ι × ℝ) × ℝ =>
      W z • EuclideanSpace.basisFun ι ℝ a) := hW.smul contDiff_const
  have hb : ContDiff ℝ ∞ (fun z : (EuclideanSpace ℝ ι × ℝ) × ℝ =>
      fastProfileDerivative (profileFamilyAt W z.2) z.1 • EuclideanSpace.basisFun ι ℝ b) := hs.smul contDiff_const
  have hr : ContDiff ℝ ∞ (fun z : (EuclideanSpace ℝ ι × ℝ) × ℝ => z.2 •
      (slowProfileGradient (profileFamilyAt W z.2) z.1 +
        W z • gradient (amplitudeFamilyAt ell z.2) z.1.1 +
        fastProfileDerivative (profileFamilyAt W z.2) z.1 • gradient (amplitudeFamilyAt theta z.2) z.1.1)) :=
    contDiff_snd.smul ((hg.add (hW.smul he)).add (hs.smul ht))
  convert! (ha.add hb).add hr using 1

def residualFamily (J : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (p : ℝ) (a b : ι)
    (logWeight : EuclideanSpace ℝ ι → ℝ) (ell theta : EuclideanSpace ℝ ι × ℝ → ℝ)
    (W : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ) (z : (EuclideanSpace ℝ ι × ℝ) × ℝ) : ℝ :=
  independentNonlinearOperator J p z.2 a b logWeight
    (amplitudeFamilyAt ell z.2) (amplitudeFamilyAt theta z.2) (profileFamilyAt W z.2) z.1

theorem residualFamily_contDiff (J : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hJ : ContDiff ℝ ∞ J) (p : ℝ) (a b : ι) (logWeight : EuclideanSpace ℝ ι → ℝ)
    (ell theta : EuclideanSpace ℝ ι × ℝ → ℝ) (W : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (hlog : ContDiff ℝ ∞ logWeight) (hell : ContDiff ℝ ∞ ell)
    (htheta : ContDiff ℝ ∞ theta) (hW : ContDiff ℝ ∞ W) :
    ContDiff ℝ ∞ (residualFamily J p a b logWeight ell theta W) := by
  classical
  let F : (EuclideanSpace ℝ ι × ℝ) × ℝ → EuclideanSpace ℝ ι :=
    fun z => J (normalizedGradientFamily a b ell theta W z)
  have hF : ContDiff ℝ ∞ F := by
    convert! hJ.comp (normalizedGradientFamily_contDiff a b ell theta W hell htheta hW) using 1
  have hD := Parametric.partialFirst_contDiff F hF
  have heq : residualFamily J p a b logWeight ell theta W =
      fun z => fluxFieldResidualJet p z.2 a b logWeight (amplitudeFamilyAt ell z.2)
        (amplitudeFamilyAt theta z.2) z.1 (F z) (Parametric.partialFirst F z) := by
    funext z
    have hslice := Parametric.partialFirst_hasFDerivAt F hF z.1 z.2
    change fluxFieldResidual p z.2 a b logWeight (amplitudeFamilyAt ell z.2)
      (amplitudeFamilyAt theta z.2) (fun q => F (q, z.2)) z.1 = _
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
      | @insert i S hi ih =>
        simpa only [Finset.sum_insert hi] using (hcoord i).add ih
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

def residualCoefficient (J : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (p : ℝ) (a b : ι)
    (logWeight : EuclideanSpace ℝ ι → ℝ) (ell theta : EuclideanSpace ℝ ι × ℝ → ℝ)
    (W : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ) (k : ℕ) : EuclideanSpace ℝ ι × ℝ → ℝ :=
  Approximation.smoothCoefficient (residualFamily J p a b logWeight ell theta W) k

/-- Every forcing coefficient used by the recursion is jointly smooth,
derived from the actual nonlinear residual and an integral remainder. -/
theorem residualCoefficient_contDiff (J : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hJ : ContDiff ℝ ∞ J) (p : ℝ) (a b : ι) (logWeight : EuclideanSpace ℝ ι → ℝ)
    (ell theta : EuclideanSpace ℝ ι × ℝ → ℝ) (W : (EuclideanSpace ℝ ι × ℝ) × ℝ → ℝ)
    (hlog : ContDiff ℝ ∞ logWeight) (hell : ContDiff ℝ ∞ ell)
    (htheta : ContDiff ℝ ∞ theta) (hW : ContDiff ℝ ∞ W) (k : ℕ) :
    ContDiff ℝ ∞ (residualCoefficient J p a b logWeight ell theta W k) :=
  Approximation.smoothCoefficient_contDiff _
    (residualFamily_contDiff J hJ p a b logWeight ell theta W hlog hell htheta hW) k

end

end WeightedCalderon.Profile
