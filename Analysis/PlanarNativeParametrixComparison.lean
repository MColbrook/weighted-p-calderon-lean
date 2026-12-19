module
public import UniformHarmonicPuncturedReading
public import MatrixHarmonicCutoffGeometry
public import NativeMatrixPointRemainderReading
public import PlanarMatrixContinuousReadout
import Mathlib.Tactic

/-! A genuine two-dimensional native point-source family differs uniformly from
an actual L2-residual parametrix on ONE smaller ball. The unshifted inverse is
fixed before every pole. Its bounded continuous rough-source readout and the
annular order-zero budget are constructed. No kernel column L1, pole L2,
harmonic-reading or desired Green-bound certificate is assumed.
New assembly: Codex AI; earlier attributed native variational,
elliptic, Morrey and harmonic-distribution estimates retain their provenance. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory TopologicalSpace Metric
open SobolevSpace.GraphSpace WeightedCalderon.GreenSource CalderonN
open scoped ContDiff Topology ENNReal Distributions Sobolev BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem exists_planar_native_point_parametrix_comparison
    (Ω : Opens E) (hΩb : Bornology.IsBounded (Ω : Set E))
    (A : Fin 2 → Fin 2 → DerivLp 2 ∞ (Ω : Set E)) {alpha : ℝ}
    (hA : AEUniformlyElliptic A alpha)
    (a : Fin 2 → Fin 2 → E → ℝ) (ha : ∀ i j,ContDiff ℝ ∞ (a i j))
    (hs : ∀ i j x,a i j x = a j i x)
    (hpos : ∀ x ∈ (Ω : Set E),Matrix.PosDef (fun i j => a i j x))
    (hArep : ∀ i j,(A i j : E → ℝ)
      =ᵐ[SobolevSpace.domainMeasure 2 (Ω : Set E)] a i j)
    (U : E → 𝓓'(Ω,ℝ))
    (hU : ∀ q ∈ (Ω : Set E),∀ psi : 𝓓(Ω,ℝ),
      U q (matrixTestOperator a ha Ω psi) = psi q)
    (G P : E × E → ℝ)
    (hG : ContDiffOn ℝ ∞ G (OffDiagonal (Ω : Set E)))
    (hP : ContDiffOn ℝ ∞ P (OffDiagonal (Ω : Set E)))
    (hPli : ∀ q ∈ (Ω : Set E),LocallyIntegrableOn (fun x => P (x,q)) (Ω : Set E))
    (hUReading : ∀ q ∈ (Ω : Set E),
      (U q).comp (TestFunction.monoCLM ℝ :
        𝓓(⟨(Ω : Set E) \ {q},Ω.isOpen.sdiff isClosed_singleton⟩,ℝ) →L[ℝ] 𝓓(Ω,ℝ)) =
      Distribution.ofFun ⟨(Ω : Set E) \ {q},Ω.isOpen.sdiff isClosed_singleton⟩
        (fun x => G (x,q)) (volume.restrict ((Ω : Set E) \ {q})) ⊤)
    (F : E → DerivLp 2 2 (Ω : Set E)) (N : ℝ) (hN : 0 ≤ N)
    (hF : ∀ q ∈ (Ω : Set E),‖F q‖ ≤ N)
    (hPoint : ∀ q ∈ (Ω : Set E),∀ psi : E → ℝ,
      ContDiff ℝ ∞ psi → HasCompactSupport psi → tsupport psi ⊆ (Ω : Set E) →
      (∫ x,P (x,q) * scalarMatrixNegativeDivergence a psi x) =
        psi q + ∫ x,F q x * psi x ∂volume.restrict (Ω : Set E))
    (q0 : E) (hq0 : q0 ∈ (Ω : Set E)) :
    ∃ r > 0,Metric.closedBall q0 r ⊆ (Ω : Set E) ∧
      ∃ C : ℝ,0 ≤ C ∧ ∀ x ∈ Metric.closedBall q0 r,
        ∀ q ∈ Metric.closedBall q0 r,x ≠ q → |G (x,q)-P (x,q)| ≤ C := by
  obtain ⟨O,hqO,hOΩ,K,hOK,V,hV,hVc,hVΩ,
    Ua,hUa,hUac,hUaV,hKUa,L,hLUa,chi,hchi,hchic,hchiV,
    W,hW,hOW,hchiW,hAnnulus⟩ := exists_matrix_harmonic_cutoff_geometry Ω q0 hq0
  have hOV : (O : Set E) ⊆ V := by
    intro x hx
    apply hchiV
    apply subset_tsupport chi
    change chi x ≠ 0
    rw [(hchiW x (hOW hx)).self_of_nhds]
    norm_num
  have hVsub : V ⊆ (Ω : Set E) := subset_closure.trans hVΩ
  have hUasub : Ua ⊆ (Ω : Set E) :=
    subset_closure.trans (hUaV.trans hVsub)
  obtain ⟨epsilon,hepsilon,hepsilonO⟩ := Metric.isOpen_iff.mp O.isOpen q0 hqO
  let r : ℝ := epsilon/2
  have hr : 0 < r := by dsimp only [r]; linarith
  let Q : Set E := Metric.closedBall q0 r
  have hQc : IsCompact Q := isCompact_closedBall _ _
  have hQO : Q ⊆ (O : Set E) :=
    (Metric.closedBall_subset_ball (by dsimp only [r]; linarith)).trans hepsilonO
  have hQΩ : Q ⊆ (Ω : Set E) := hQO.trans hOΩ
  have hQV : Q ⊆ V := hQO.trans hOV
  obtain ⟨Vr,hVr,hVVr,hVrΩ,hVrc⟩ :=
    exists_open_between_and_isCompact_closure hVc Ω.isOpen hVΩ
  obtain ⟨J,hJ,CJ,hCJ,hJbound⟩ :=
    exists_planar_matrixSource_bounded_continuous_readout Ω hΩb A hA a
      (fun i j => (ha i j).contDiffOn) hArep
      Vr V hVr hV hVrc hVrΩ hVc hVVr
  let vF : E → E → ℝ := fun q =>
    Function.extend Subtype.val (J (F q)) (fun _ : E => (0 : ℝ))
  have hvF (q : E) : ContinuousOn (vF q) V :=
    continuousSubtypeL2CLM_continuousOn V (J (F q))
  have hJF (q : E) (hq : q ∈ Q) (x : E) (hx : x ∈ V) :
      |vF q x| ≤ CJ*N := by
    have he : vF q x = J (F q) (⟨x,hx⟩ : V) := by
      exact Subtype.coe_injective.extend_apply
        (J (F q)) (fun _ : E => (0 : ℝ)) (⟨x,hx⟩ : V)
    rw [he]
    exact (hJbound (F q) ⟨x,hx⟩).trans
      (mul_le_mul_of_nonneg_left (hF q (hQΩ hq)) hCJ.le)
  have hLP : (L : Set E) ×ˢ Q ⊆ OffDiagonal (Ω : Set E) := by
    intro p hp
    refine ⟨hUasub (hLUa hp.1),hQΩ hp.2,?_⟩
    intro he
    exact (disjoint_left.mp hKUa) (hOK (hQO hp.2)) (he ▸ hLUa hp.1)
  have hLC : IsCompact ((L : Set E) ×ˢ Q) := L.isCompact.prod hQc
  obtain ⟨CG,hCG⟩ := hLC.exists_bound_of_continuousOn (hG.continuousOn.mono hLP)
  obtain ⟨CP,hCP⟩ := hLC.exists_bound_of_continuousOn (hP.continuousOn.mono hLP)
  let M : ℝ := max CG 0 + max CP 0 + CJ*N
  have hM : 0 ≤ M := by
    exact add_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _))
      (mul_nonneg hCJ.le hN)
  let H : E × E → ℝ := fun p => G p - P p + vF p.2 p.1
  let R : ∀ q ∈ Q,𝓓'(Ω,ℝ) := fun q _ =>
    nativeMatrixPointRemainder Ω (U q) (fun x => P (x,q))
      ((matrixDirichletSource (by norm_num) hΩb A hA (F q)).val)
  have hGq (q : E) (hq : q ∈ Q) :
      ContDiffOn ℝ ∞ (fun x => G (x,q)) ((Ω : Set E) \ {q}) :=
    hG.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun x hx => ⟨hx.1,hQΩ hq,fun he => hx.2 (mem_singleton_iff.mpr he)⟩)
  have hPq (q : E) (hq : q ∈ Q) :
      ContDiffOn ℝ ∞ (fun x => P (x,q)) ((Ω : Set E) \ {q}) :=
    hP.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun x hx => ⟨hx.1,hQΩ hq,fun he => hx.2 (mem_singleton_iff.mpr he)⟩)
  have hVqΩq (q : E) : V \ {q} ⊆ (Ω : Set E) \ {q} :=
    fun x hx => ⟨hVsub hx.1,hx.2⟩
  have hHc (q : E) (hq : q ∈ Q) :
      ContinuousOn (fun x => H (x,q)) (V \ {q}) :=
    ((hGq q hq).continuousOn.mono (hVqΩq q)).sub
      ((hPq q hq).continuousOn.mono (hVqΩq q)) |>.add
        ((hvF q).mono sdiff_subset)
  have hRHarm (q : E) (hq : q ∈ Q) (psi : 𝓓(Ω,ℝ)) :
      R q hq (matrixTestOperator a ha Ω psi) = 0 :=
    nativeMatrixPointRemainder_harmonic Ω A a ha hs hArep (F q)
      ((matrixDirichletSource (by norm_num) hΩb A hA (F q)).val)
      (matrixDirichletSource_interiorWeak Ω (by norm_num) hΩb A hA (F q))
      q (U q) (hU q (hQΩ hq)) (fun x => P (x,q))
      (hPli q (hQΩ hq)) (hPoint q (hQΩ hq)) psi
  have hRRead (q : E) (hq : q ∈ Q) :
      (R q hq).comp (TestFunction.monoCLM ℝ :
        𝓓(⟨V \ {q},hV.sdiff isClosed_singleton⟩,ℝ) →L[ℝ] 𝓓(Ω,ℝ)) =
      Distribution.ofFun ⟨V \ {q},hV.sdiff isClosed_singleton⟩
        (fun x => H (x,q)) (volume.restrict (V \ {q})) ⊤ := by
    let Vq : Opens E := ⟨V \ {q},hV.sdiff isClosed_singleton⟩
    let Oq : Opens E := ⟨(Ω : Set E) \ {q},Ω.isOpen.sdiff isClosed_singleton⟩
    have hVqOq : Vq ≤ Oq := hVqΩq q
    have hVqΩ : Vq ≤ Ω := fun x hx => hVsub hx.1
    have hUR : (U q).comp
        (TestFunction.monoCLM ℝ : 𝓓(Vq,ℝ) →L[ℝ] 𝓓(Ω,ℝ)) =
        Distribution.ofFun Vq (fun x => G (x,q))
          (volume.restrict (Vq : Set E)) ⊤ := by
      rw [← native_distribution_restrict_trans Ω Oq Vq hVqOq sdiff_subset (U q),
        hUReading q (hQΩ hq)]
      exact native_ofFun_restrict Vq Oq hVqOq _
        ((hGq q hq).continuousOn.locallyIntegrableOn Oq.isOpen.measurableSet)
    exact nativeMatrixPointRemainder_local_reading Vq Ω hVqΩ (U q)
      (fun x => P (x,q)) (hPli q (hQΩ hq))
      ((matrixDirichletSource (by norm_num) hΩb A hA (F q)).val)
      (fun x => G (x,q)) (vF q)
      (((hGq q hq).mono hVqOq).continuousOn.locallyIntegrableOn Vq.isOpen.measurableSet)
      ((hvF q).mono sdiff_subset)
      (ae_mono (domainMeasure_le (n := 2) (show (Vq : Set E) ⊆ V from sdiff_subset))
        (hJ (F q))) hUR
  have hAnnBound (q : E) (hq : q ∈ Q) (x : E) (hx : x ∈ (L : Set E)) :
      |H (x,q)| ≤ M := by
    have hg00 : |G (x,q)| ≤ CG := by
      simpa only [Real.norm_eq_abs] using hCG (x,q) ⟨hx,hq⟩
    have hp00 : |P (x,q)| ≤ CP := by
      simpa only [Real.norm_eq_abs] using hCP (x,q) ⟨hx,hq⟩
    have hg0 := hg00.trans (le_max_left CG 0)
    have hp0 := hp00.trans (le_max_left CP 0)
    have hj0 := hJF q hq x (hUaV (subset_closure (hLUa hx)))
    rcases abs_le.mp hg0 with ⟨hglo,hghi⟩
    rcases abs_le.mp hp0 with ⟨hplo,hphi⟩
    rcases abs_le.mp hj0 with ⟨hjlo,hjhi⟩
    change |G (x,q)-P (x,q)+vF q x| ≤ max CG 0 + max CP 0 + CJ*N
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨CR,hCR,hBoundR⟩ := exists_uniform_harmonic_punctured_reading_bound
    Ω O hOΩ (by norm_num) hΩb A hA a ha hs hArep K hOK
    V hV hVc hVΩ Ua hUa hUac hUaV hKUa
    (fun x hx => hpos x (hUasub hx)) L hLUa
    chi hchi hchic hchiV W hW hOW hchiW hAnnulus
    Q hQc hQO (fun x hx => hpos x (hOΩ hx))
    R H hHc hRHarm hRRead M hM hAnnBound
  refine ⟨r,hr,hQΩ,CR+CJ*N,add_nonneg hCR (mul_nonneg hCJ.le hN),?_⟩
  intro x hx q hq hxq
  have hh := hBoundR q hq x hx hxq
  have hj := hJF q hq x (hQV hx)
  have hh' : |G (x,q)-P (x,q)+vF q x| ≤ CR := hh
  rcases abs_le.mp hh' with ⟨hhlo,hhhi⟩
  rcases abs_le.mp hj with ⟨hjlo,hjhi⟩
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end WeightedCalderon.DistributionRegularity
