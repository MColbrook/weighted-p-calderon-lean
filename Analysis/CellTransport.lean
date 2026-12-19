module

public import ProfileCR
public import CellFamily
public import CRLocal

/-!
# The full smooth periodic cell transport proposition

All slow derivatives below are literal Frechet derivatives in Euclidean
coordinate directions. The open slow domain is arbitrary. The periodic
solution uses the canonical weighted orthogonal inverse, with joint
smoothness in slow and fast variables. Local existence uses the explicit
Fourier CR solver, including every transverse parameter.

Source: Colbrook, weighted_p_calderon.tex, Proposition 3.1, lines 896--940.
The Wolff profile and transport moments are developed in the imported
profile modules, with Wolff and Salo--Zhong attribution there.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open Set Filter
open scoped Topology ContDiff

noncomputable section

variable {ι : Type} [Fintype ι]

def coordinateDerivative (i : ι) (f : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.basisFun ι ℝ i)

theorem coordinateDerivative_contDiffOn
    (U : Set (EuclideanSpace ℝ ι)) (hU : IsOpen U) (f : EuclideanSpace ℝ ι → ℝ)
    (hf : ContDiffOn ℝ ∞ f U) (i : ι) :
    ContDiffOn ℝ ∞ (coordinateDerivative i f) U :=
  (hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

def transportFamily (p : ℝ) (hp : 1 < p) (a b : ι)
    (F : EuclideanSpace ℝ ι × ℝ → ℝ) (ell theta : EuclideanSpace ℝ ι → ℝ)
    (z : EuclideanSpace ℝ ι × ℝ) : ℝ :=
  transportResidual p hp (fun s => F (z.1, s))
    (coordinateDerivative a ell z.1) (coordinateDerivative b ell z.1)
    (coordinateDerivative a theta z.1) (coordinateDerivative b theta z.1) z.2

def SatisfiesCellCR (p : ℝ) (hp : 1 < p) (a b : ι)
    (F : EuclideanSpace ℝ ι × ℝ → ℝ) (ell theta : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) : Prop :=
  coordinateDerivative a ell x - coordinateDerivative b theta x =
    -cellMomentAmplitude p hp (fun s => F (x, s)) / (Real.pi * p) ∧
  coordinateDerivative b ell x + coordinateDerivative a theta x =
    -cellMomentPhase p hp (fun s => F (x, s)) / (Real.pi * p)

def IsCellTransportFamily (p : ℝ) (hp : 1 < p)
    (U : Set (EuclideanSpace ℝ ι)) (a b : ι)
    (F : EuclideanSpace ℝ ι × ℝ → ℝ) (ell theta : EuclideanSpace ℝ ι → ℝ)
    (v : EuclideanSpace ℝ ι × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ v (U ×ˢ (univ : Set ℝ)) ∧ ∀ x ∈ U,
    Function.Periodic (fun s => v (x, s)) (profilePeriod p) ∧
    ∀ s, cellOperator p hp (fun t => v (x, t)) s + transportFamily p hp a b F ell theta (x, s) = 0

theorem transportFamily_contDiffOn (p : ℝ) (hp : 1 < p)
    (U : Set (EuclideanSpace ℝ ι)) (hU : IsOpen U) (a b : ι)
    (F : EuclideanSpace ℝ ι × ℝ → ℝ) (ell theta : EuclideanSpace ℝ ι → ℝ)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set ℝ)))
    (hell : ContDiffOn ℝ ∞ ell U) (htheta : ContDiffOn ℝ ∞ theta U) :
    ContDiffOn ℝ ∞ (transportFamily p hp a b F ell theta) (U ×ˢ (univ : Set ℝ)) := by
  have slow (f : EuclideanSpace ℝ ι → ℝ) (hf : ContDiffOn ℝ ∞ f U) :
      ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℝ ι × ℝ => f z.1) (U ×ˢ (univ : Set ℝ)) :=
    hf.comp contDiffOn_fst (fun _ hz => hz.1)
  have fast (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
      ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ ι × ℝ => f z.2) := hf.comp contDiff_snd
  have he₁ := slow _ (coordinateDerivative_contDiffOn U hU ell hell a)
  have he₂ := slow _ (coordinateDerivative_contDiffOn U hU ell hell b)
  have ht₁ := slow _ (coordinateDerivative_contDiffOn U hU theta htheta a)
  have ht₂ := slow _ (coordinateDerivative_contDiffOn U hU theta htheta b)
  have h₁ := fast _ (transportAction_contDiff p (cellB11 p hp) (cellB12 p hp) (wave p hp)
    (cellB11_contDiff p hp) (cellB12_contDiff p hp) (wave_contDiff p hp))
  have h₂ := fast _ (transportAction_contDiff p (cellB12 p hp) (cellB22 p hp) (wave p hp)
    (cellB12_contDiff p hp) (cellB22_contDiff p hp) (wave_contDiff p hp))
  have h₃ := fast _ (transportAction_contDiff p (cellB11 p hp) (cellB12 p hp) (waveSlope p hp)
    (cellB11_contDiff p hp) (cellB12_contDiff p hp) (waveSlope_contDiff p hp))
  have h₄ := fast _ (transportAction_contDiff p (cellB12 p hp) (cellB22 p hp) (waveSlope p hp)
    (cellB12_contDiff p hp) (cellB22_contDiff p hp) (waveSlope_contDiff p hp))
  convert! ((((he₁.mul h₁.contDiffOn).add (he₂.mul h₂.contDiffOn)).add
    (ht₁.mul h₃.contDiffOn)).add (ht₂.mul h₄.contDiffOn)).add hF using 1

theorem transportFamily_periodic (p : ℝ) (hp : 1 < p) (a b : ι)
    (F : EuclideanSpace ℝ ι × ℝ → ℝ) (ell theta : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) (hFp : Function.Periodic (fun s => F (x, s)) (profilePeriod p)) :
    Function.Periodic (fun s => transportFamily p hp a b F ell theta (x, s)) (profilePeriod p) := by
  convert! transportResidual_periodic p hp _ hFp
    (coordinateDerivative a ell x) (coordinateDerivative b ell x)
    (coordinateDerivative a theta x) (coordinateDerivative b theta x) using 1

theorem transportFamily_moments_iff_CR (p : ℝ) (hp : 1 < p) (a b : ι)
    (F : EuclideanSpace ℝ ι × ℝ → ℝ) (ell theta : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) (hFx : Continuous (fun s => F (x, s))) :
    (cellMomentAmplitude p hp (fun s => -transportFamily p hp a b F ell theta (x, s)) = 0 ∧
     cellMomentPhase p hp (fun s => -transportFamily p hp a b F ell theta (x, s)) = 0) ↔
      SatisfiesCellCR p hp a b F ell theta x := by
  change (weightedMoment p hp (wave p hp) (fun s => -_) = 0 ∧
    weightedMoment p hp (waveSlope p hp) (fun s => -_) = 0) ↔ _
  rw [weightedMoment_neg, weightedMoment_neg, neg_eq_zero, neg_eq_zero]
  convert! projected_transport_iff_CR p hp (fun s => F (x, s)) hFx
    (coordinateDerivative a ell x) (coordinateDerivative b ell x)
    (coordinateDerivative a theta x) (coordinateDerivative b theta x) using 1

/-- Full open-domain transport equivalence, with the actual smooth
periodic solution and the weighted orthogonality normalization. -/
theorem normalized_transport_family_iff_CR (p : ℝ) (hp : 1 < p)
    (U : Set (EuclideanSpace ℝ ι)) (hU : IsOpen U) (a b : ι)
    (F : EuclideanSpace ℝ ι × ℝ → ℝ) (ell theta : EuclideanSpace ℝ ι → ℝ)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set ℝ)))
    (hFp : ∀ x ∈ U, Function.Periodic (fun s => F (x, s)) (profilePeriod p))
    (hell : ContDiffOn ℝ ∞ ell U) (htheta : ContDiffOn ℝ ∞ theta U) :
    (∃ v : EuclideanSpace ℝ ι × ℝ → ℝ,
      IsNormalizedCellFamily p hp U (fun z => -transportFamily p hp a b F ell theta z) v) ↔
      ∀ x ∈ U, SatisfiesCellCR p hp a b F ell theta x := by
  have hR := transportFamily_contDiffOn p hp U hU a b F ell theta hF hell htheta
  have hRp : ∀ x ∈ U, Function.Periodic
      (fun s => -transportFamily p hp a b F ell theta (x, s)) (profilePeriod p) := by
    intro x hx s
    change -transportFamily p hp a b F ell theta (x, s + profilePeriod p) =
      -transportFamily p hp a b F ell theta (x, s)
    convert! congrArg Neg.neg (transportFamily_periodic p hp a b F ell theta x (hFp x hx) s) using 1
  rw [cell_family_range_iff_moments p hp U hU _ hR.neg hRp]
  constructor
  · intro hm x hx
    exact (transportFamily_moments_iff_CR p hp a b F ell theta x
      (Parametric.contDiff_slice U hU F hF x hx).continuous).mp (hm x hx)
  · intro hm x hx
    exact (transportFamily_moments_iff_CR p hp a b F ell theta x
      (Parametric.contDiff_slice U hU F hF x hx).continuous).mpr (hm x hx)

theorem normalized_transport_family_unique (p : ℝ) (hp : 1 < p)
    (U : Set (EuclideanSpace ℝ ι)) (hU : IsOpen U) (a b : ι)
    (F : EuclideanSpace ℝ ι × ℝ → ℝ) (ell theta : EuclideanSpace ℝ ι → ℝ)
    (v w : EuclideanSpace ℝ ι × ℝ → ℝ)
    (hv : IsNormalizedCellFamily p hp U (fun z => -transportFamily p hp a b F ell theta z) v)
    (hw : IsNormalizedCellFamily p hp U (fun z => -transportFamily p hp a b F ell theta z) w) :
    EqOn v w (U ×ˢ (univ : Set ℝ)) :=
  normalized_cell_family_unique p hp U hU _ v w hv hw

/-- Existence of an arbitrary smooth periodic solution, exactly as in the
source, is equivalent to the two actual slow coordinate CR equations. -/
theorem cell_transport_family_iff_CR (p : ℝ) (hp : 1 < p)
    (U : Set (EuclideanSpace ℝ ι)) (hU : IsOpen U) (a b : ι)
    (F : EuclideanSpace ℝ ι × ℝ → ℝ) (ell theta : EuclideanSpace ℝ ι → ℝ)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set ℝ)))
    (hFp : ∀ x ∈ U, Function.Periodic (fun s => F (x, s)) (profilePeriod p))
    (hell : ContDiffOn ℝ ∞ ell U) (htheta : ContDiffOn ℝ ∞ theta U) :
    (∃ v : EuclideanSpace ℝ ι × ℝ → ℝ, IsCellTransportFamily p hp U a b F ell theta v) ↔
      ∀ x ∈ U, SatisfiesCellCR p hp a b F ell theta x := by
  constructor
  · rintro ⟨v, hv, hsol⟩ x hx
    have hvx := Parametric.contDiff_slice U hU v hv x hx
    have hFx := Parametric.contDiff_slice U hU F hF x hx
    exact (smooth_cell_transport_iff_CR p hp (fun s => F (x, s)) hFx (hFp x hx)
      (coordinateDerivative a ell x) (coordinateDerivative b ell x)
      (coordinateDerivative a theta x) (coordinateDerivative b theta x)).mp
      ⟨fun s => v (x, s), hvx, (hsol x hx).1, (hsol x hx).2⟩
  · intro hm
    obtain ⟨v, hv, hsol⟩ := (normalized_transport_family_iff_CR p hp U hU a b F ell theta
      hF hFp hell htheta).mpr hm
    refine ⟨v, hv, fun x hx => ⟨(hsol x hx).1, fun s => ?_⟩⟩
    have h := (hsol x hx).2.1 s
    linarith

/-- Real and imaginary parts of the literal CR operator are exactly the
two coordinate transport equations, with actual Frechet derivatives. -/
theorem dbar_re_im_coordinates (u : EuclideanSpace ℝ ι → ℂ)
    (x : EuclideanSpace ℝ ι) (hu : DifferentiableAt ℝ u x) (a b : ι) :
    (CR.dbar (EuclideanSpace.basisFun ι ℝ a) (EuclideanSpace.basisFun ι ℝ b) u x).re =
      coordinateDerivative a (fun y => (u y).re) x - coordinateDerivative b (fun y => (u y).im) x ∧
    (CR.dbar (EuclideanSpace.basisFun ι ℝ a) (EuclideanSpace.basisFun ι ℝ b) u x).im =
      coordinateDerivative b (fun y => (u y).re) x + coordinateDerivative a (fun y => (u y).im) x := by
  have hre : fderiv ℝ (fun y => (u y).re) x = Complex.reCLM.comp (fderiv ℝ u x) := by
    convert! (Complex.reCLM.hasFDerivAt.comp x hu.hasFDerivAt).fderiv using 1
  have him : fderiv ℝ (fun y => (u y).im) x = Complex.imCLM.comp (fderiv ℝ u x) := by
    convert! (Complex.imCLM.hasFDerivAt.comp x hu.hasFDerivAt).fderiv using 1
  unfold CR.dbar coordinateDerivative
  rw [hre, him]
  simp [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply, add_comm,
    sub_eq_add_neg]

def cellCRForcing (p : ℝ) (hp : 1 < p) (F : EuclideanSpace ℝ ι × ℝ → ℝ)
    (x : EuclideanSpace ℝ ι) : ℂ :=
  ((-cellMomentAmplitude p hp (fun s => F (x, s)) / (Real.pi * p) : ℝ) : ℂ) +
    Complex.I * ((-cellMomentPhase p hp (fun s => F (x, s)) / (Real.pi * p) : ℝ) : ℂ)

omit [Fintype ι] in
theorem cellCRForcing_eq_source (p : ℝ) (hp : 1 < p) (F : EuclideanSpace ℝ ι × ℝ → ℝ)
    (x : EuclideanSpace ℝ ι) :
    cellCRForcing p hp F x =
      -((cellMomentAmplitude p hp (fun s => F (x, s)) : ℂ) +
        Complex.I * (cellMomentPhase p hp (fun s => F (x, s)) : ℂ)) / (Real.pi * p : ℂ) := by
  unfold cellCRForcing
  push_cast
  ring

omit [Fintype ι] in
theorem cellCRForcing_re (p : ℝ) (hp : 1 < p) (F : EuclideanSpace ℝ ι × ℝ → ℝ)
    (x : EuclideanSpace ℝ ι) :
    (cellCRForcing p hp F x).re = -cellMomentAmplitude p hp (fun s => F (x, s)) / (Real.pi * p) := by
  simp only [cellCRForcing, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, one_mul, sub_zero, add_zero]

omit [Fintype ι] in
theorem cellCRForcing_im (p : ℝ) (hp : 1 < p) (F : EuclideanSpace ℝ ι × ℝ → ℝ)
    (x : EuclideanSpace ℝ ι) :
    (cellCRForcing p hp F x).im = -cellMomentPhase p hp (fun s => F (x, s)) / (Real.pi * p) := by
  simp only [cellCRForcing, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add]

def complexSlowField (ell theta : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) : ℂ :=
  (ell x : ℂ) + Complex.I * (theta x : ℂ)

theorem satisfiesCellCR_iff_complex (p : ℝ) (hp : 1 < p) (a b : ι)
    (F : EuclideanSpace ℝ ι × ℝ → ℝ) (ell theta : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) (hell : DifferentiableAt ℝ ell x)
    (htheta : DifferentiableAt ℝ theta x) :
    SatisfiesCellCR p hp a b F ell theta x ↔
      CR.dbar (EuclideanSpace.basisFun ι ℝ a) (EuclideanSpace.basisFun ι ℝ b)
        (complexSlowField ell theta) x = cellCRForcing p hp F x := by
  have hu : DifferentiableAt ℝ (complexSlowField ell theta) x := by
    unfold complexSlowField
    fun_prop
  have hre : (fun y => (complexSlowField ell theta y).re) = ell := by
    funext y
    simp [complexSlowField]
  have him : (fun y => (complexSlowField ell theta y).im) = theta := by
    funext y
    simp [complexSlowField]
  have hc := dbar_re_im_coordinates (complexSlowField ell theta) x hu a b
  rw [hre, him] at hc
  constructor
  · intro h
    apply Complex.ext
    · rw [hc.1, cellCRForcing_re]
      exact h.1
    · rw [hc.2, cellCRForcing_im]
      exact h.2
  · intro h
    constructor
    · rw [← hc.1, h, cellCRForcing_re]
    · rw [← hc.2, h, cellCRForcing_im]

/-- The source's displayed complex CR equation is equivalent to full
jointly smooth periodic cell solvability on the arbitrary open domain. -/
theorem cell_transport_family_iff_complex_CR (p : ℝ) (hp : 1 < p)
    (U : Set (EuclideanSpace ℝ ι)) (hU : IsOpen U) (a b : ι)
    (F : EuclideanSpace ℝ ι × ℝ → ℝ) (ell theta : EuclideanSpace ℝ ι → ℝ)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set ℝ)))
    (hFp : ∀ x ∈ U, Function.Periodic (fun s => F (x, s)) (profilePeriod p))
    (hell : ContDiffOn ℝ ∞ ell U) (htheta : ContDiffOn ℝ ∞ theta U) :
    (∃ v : EuclideanSpace ℝ ι × ℝ → ℝ, IsCellTransportFamily p hp U a b F ell theta v) ↔
      ∀ x ∈ U, CR.dbar (EuclideanSpace.basisFun ι ℝ a) (EuclideanSpace.basisFun ι ℝ b)
        (complexSlowField ell theta) x = cellCRForcing p hp F x := by
  rw [cell_transport_family_iff_CR p hp U hU a b F ell theta hF hFp hell htheta]
  constructor
  · intro hm x hx
    exact (satisfiesCellCR_iff_complex p hp a b F ell theta x
      ((hell.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
      ((htheta.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))).mp (hm x hx)
  · intro hm x hx
    exact (satisfiesCellCR_iff_complex p hp a b F ell theta x
      ((hell.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
      ((htheta.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))).mpr (hm x hx)

theorem cellCRForcing_contDiffOn (p : ℝ) (hp : 1 < p)
    (U : Set (EuclideanSpace ℝ ι)) (hU : IsOpen U) (F : EuclideanSpace ℝ ι × ℝ → ℝ)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set ℝ))) :
    ContDiffOn ℝ ∞ (cellCRForcing p hp F) U := by
  have hA : ContDiffOn ℝ ∞ (fun x => cellMomentAmplitude p hp (fun s => F (x, s))) U := by
    have hG : ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℝ ι × ℝ =>
        cellWeight p hp z.2 * wave p hp z.2 * F z) (U ×ˢ (univ : Set ℝ)) :=
      ((((cellWeight_contDiff p hp).comp contDiff_snd).contDiffOn).mul
        (((wave_contDiff p hp).comp contDiff_snd).contDiffOn)).mul hF
    exact Parametric.contDiffOn_intervalIntegral U hU _ hG 0 (profilePeriod p)
  have hB : ContDiffOn ℝ ∞ (fun x => cellMomentPhase p hp (fun s => F (x, s))) U := by
    have hG : ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℝ ι × ℝ =>
        cellWeight p hp z.2 * waveSlope p hp z.2 * F z) (U ×ˢ (univ : Set ℝ)) :=
      ((((cellWeight_contDiff p hp).comp contDiff_snd).contDiffOn).mul
        (((waveSlope_contDiff p hp).comp contDiff_snd).contDiffOn)).mul hF
    exact Parametric.contDiffOn_intervalIntegral U hU _ hG 0 (profilePeriod p)
  have hA' := Complex.ofRealCLM.contDiff.comp_contDiffOn (hA.neg.div_const (Real.pi * p))
  have hB' := Complex.ofRealCLM.contDiff.comp_contDiffOn (hB.neg.div_const (Real.pi * p))
  exact hA'.add (contDiffOn_const.mul hB')

omit [Fintype ι] in
theorem hasCompactSupport_real_imag (u : EuclideanSpace ℝ ι → ℂ)
    (huc : HasCompactSupport u) :
    HasCompactSupport (fun x => (u x).re) ∧ HasCompactSupport (fun x => (u x).im) := by
  constructor
  · apply huc.of_isClosed_subset (isClosed_tsupport _)
    apply closure_mono
    intro x hx hz
    exact hx (by simp only [hz, Complex.zero_re])
  · apply huc.of_isClosed_subset (isClosed_tsupport _)
    apply closure_mono
    intro x hx hz
    exact hx (by simp only [hz, Complex.zero_im])

/-- The source's local triple exists for every smooth periodic forcing,
jointly in all slow coordinates, near any prescribed compact subset of
the original open domain. Both slow coefficients may be chosen compactly
supported, as used in the subsequent finite approximation construction. -/
theorem exists_local_cell_transport_triple (p : ℝ) (hp : 1 < p)
    (K U : Set (EuclideanSpace ℝ ι)) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (a b : ι) (hab : a ≠ b) (F : EuclideanSpace ℝ ι × ℝ → ℝ)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set ℝ)))
    (hFp : ∀ x ∈ U, Function.Periodic (fun s => F (x, s)) (profilePeriod p)) :
    ∃ (ell theta : EuclideanSpace ℝ ι → ℝ) (v : EuclideanSpace ℝ ι × ℝ → ℝ)
      (V : Set (EuclideanSpace ℝ ι)),
      ContDiff ℝ ∞ ell ∧ ContDiff ℝ ∞ theta ∧
      HasCompactSupport ell ∧ HasCompactSupport theta ∧
      IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧
      IsNormalizedCellFamily p hp V (fun z => -transportFamily p hp a b F ell theta z) v := by
  classical
  have hforcing := cellCRForcing_contDiffOn p hp U hU F hF
  obtain ⟨u, V, hu, huc, hV, hKV, hVU, hsol⟩ :=
    CR.exists_compact_smooth_dbar_eq_near_compact K U hK hU hKU
      (cellCRForcing p hp F) hforcing a b hab
  let ell : EuclideanSpace ℝ ι → ℝ := fun x => (u x).re
  let theta : EuclideanSpace ℝ ι → ℝ := fun x => (u x).im
  have hell : ContDiff ℝ ∞ ell := Complex.reCLM.contDiff.comp hu
  have htheta : ContDiff ℝ ∞ theta := Complex.imCLM.contDiff.comp hu
  have hcompact := hasCompactSupport_real_imag u huc
  have hCR : ∀ x ∈ V, SatisfiesCellCR p hp a b F ell theta x := by
    intro x hx
    have hc := dbar_re_im_coordinates u x (hu.differentiable (by simp) x) a b
    constructor
    · change coordinateDerivative a (fun y => (u y).re) x -
        coordinateDerivative b (fun y => (u y).im) x = _
      rw [← hc.1, hsol x hx, cellCRForcing_re]
    · change coordinateDerivative b (fun y => (u y).re) x +
        coordinateDerivative a (fun y => (u y).im) x = _
      rw [← hc.2, hsol x hx, cellCRForcing_im]
  have hFV : ContDiffOn ℝ ∞ F (V ×ˢ (univ : Set ℝ)) :=
    hF.mono (prod_mono hVU Subset.rfl)
  obtain ⟨v, hv⟩ := (normalized_transport_family_iff_CR p hp V hV a b F ell theta hFV
    (fun x hx => hFp x (hVU hx)) hell.contDiffOn htheta.contDiffOn).mpr hCR
  exact ⟨ell, theta, v, V, hell, htheta, hcompact.1, hcompact.2, hV, hKV, hVU, hv⟩

/-- Compact support in the slow variables, uniformly for the entire
unbounded periodic-variable axis. -/
def HasCompactSlowSupport (v : EuclideanSpace ℝ ι × ℝ → ℝ) : Prop :=
  ∃ L : Set (EuclideanSpace ℝ ι), IsCompact L ∧ ∀ x ∉ L, ∀ s, v (x, s) = 0

/-- The local triple can be chosen globally smooth, globally periodic,
and compactly supported in the slow variables. The equation and
normalization hold near the prescribed compact set, exactly as required
when this local construction is used on a fixed bounded box. -/
theorem exists_compact_global_cell_transport_triple (p : ℝ) (hp : 1 < p)
    (K U : Set (EuclideanSpace ℝ ι)) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (a b : ι) (hab : a ≠ b) (F : EuclideanSpace ℝ ι × ℝ → ℝ)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set ℝ)))
    (hFp : ∀ x ∈ U, Function.Periodic (fun s => F (x, s)) (profilePeriod p)) :
    ∃ (ell theta : EuclideanSpace ℝ ι → ℝ) (v : EuclideanSpace ℝ ι × ℝ → ℝ)
      (V : Set (EuclideanSpace ℝ ι)),
      ContDiff ℝ ∞ ell ∧ ContDiff ℝ ∞ theta ∧
      HasCompactSupport ell ∧ HasCompactSupport theta ∧ ContDiff ℝ ∞ v ∧
      HasCompactSlowSupport v ∧
      (∀ x, Function.Periodic (fun s => v (x, s)) (profilePeriod p)) ∧
      IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧
      IsNormalizedCellFamily p hp V (fun z => -transportFamily p hp a b F ell theta z) v := by
  classical
  obtain ⟨ell, theta, v, V, hell, htheta, hellc, hthetac, hV, hKV, hVU, hv⟩ :=
    exists_local_cell_transport_triple p hp K U hK hU hKU a b hab F hF hFp
  obtain ⟨χ, W, hχ, hχc, hχV, hW, hKW, hWV, hχone, _⟩ :=
    Extension.exists_cutoff_one_near_compact K V hK hV hKV
  let w : EuclideanSpace ℝ ι × ℝ → ℝ := fun z => χ z.1 • v z
  have hw : ContDiff ℝ ∞ w :=
    Parametric.contDiff_cutoff_smul V hV χ hχ hχV v hv.1
  have hwc : HasCompactSlowSupport w := by
    refine ⟨tsupport χ, hχc, fun x hx s => ?_⟩
    dsimp only [w]
    rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
  have hwp : ∀ x, Function.Periodic (fun s => w (x, s)) (profilePeriod p) := by
    intro x s
    by_cases hx : x ∈ V
    · change χ x • v (x, s + profilePeriod p) = χ x • v (x, s)
      convert! congrArg (fun r : ℝ => χ x • r) ((hv.2 x hx).1 s) using 1
    · have hzero : χ x = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => hx (hχV h))
      dsimp only [w]
      rw [hzero, zero_smul, zero_smul]
  have hnorm : IsNormalizedCellFamily p hp W
      (fun z => -transportFamily p hp a b F ell theta z) w := by
    refine ⟨hw.contDiffOn, fun x hx => ?_⟩
    have harg : (fun s => w (x, s)) = (fun s => v (x, s)) := by
      funext s
      dsimp only [w]
      rw [hχone hx, one_smul]
    rw [harg]
    exact hv.2 x (hWV hx)
  exact ⟨ell, theta, w, W, hell, htheta, hellc, hthetac, hw, hwc, hwp,
    hW, hKW, hWV.trans hVU, hnorm⟩

end

end WeightedCalderon.Profile
