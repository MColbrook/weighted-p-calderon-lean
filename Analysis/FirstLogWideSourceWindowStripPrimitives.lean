module
public import FirstLogWideReferenceIntervalPrimitives
public import ActualSourceStripBase

/-! First-log uniform adaptation by Codex AI of the attributed
source-window realization of the SAME actual wide-reference strip primitives.
The source cutoff-one germ constructs the position identity and every first
row; genuine raw primitive integrals retain their literal clamped-tail height.
An explicit pointwise interval annulus is still an input at this auxiliary
interface; LargeDatumAllParameterReference constructs it from genuine data.
Author: Codex AI; attributed native source/core,
window calculus and interval estimates are reused from the imports. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open PDE.Analysis.Operator PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal Sobolev ContDiff Distributions InnerProductSpace Topology
set_option autoImplicit false
set_option maxHeartbeats 28000000
set_option backward.isDefEq.respectTransparency false

theorem exists_first_log_uniform_wide_source_window_strip_primitive_bounds {m : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1))) (EuclideanSpace ℝ (Fin (m+1))))
    (hE : ContDiff ℝ ∞ (fun x => E x)) (hEi : ContDiff ℝ ∞ (fun y => E.symm y))
    (K V : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K) (hKt : K ⊆ E.target)
    (hV : IsOpen V) (hKV : K ⊆ V)
    (J0 J1 : ℝ) (hJ1 : 0≤J1)
    (r : EuclideanSpace ℝ (Fin (m+1)) → EuclideanSpace ℝ (Fin (m+1)))
    (hr : ContDiff ℝ ∞ r) (j : Fin (m+1))
    (p theta D B : ℝ) (hp : 1 < p)
    (htheta : 0 < theta) (hthetaD : theta ≤ D) (hD : 1 ≤ D) :
    ∃ CP CR : ℝ,0 < CP ∧ 0 < CR ∧
      ∀ (b : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hb : ContDiff ℝ ∞ b),
      HasCompactSupport b →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x∈K →
        |b (E.symm x)|≤J0 ∧ ‖gradient b (E.symm x)‖≤J1) →
      ∀ (μ ε L : ℝ) (hμ : 0 < μ),μ ≤ B → (hε : 0 < ε) → (hL : 1 ≤ L) →
      ∀ (R0 R : ℝ),R0 < R →
      ∀ (N : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
        (lo k : ℝ) (hlo : 0 ≤ lo) (hk : 0 ≤ k) (hlok : lo ≤ k),k ≤ R0 →
      ∀ (θ χ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ)),
      EqOn θ.toFun (fun _ => 1) V →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),χ.toFun x ≠ 0 →
        x ∈ K ∧ ∀ t ∈ Icc lo k,
          theta*μ ≤ ‖chartGradientMap E x (r x+t • EuclideanSpace.single j 1)‖ ∧
          ‖chartGradientMap E x (r x+t • EuclideanSpace.single j 1)‖ ≤ D*μ) →
      let Dom : Opens (EuclideanSpace ℝ (Fin (m+1))) :=
        ⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩
      let Y := nativeWindowCoordinates Dom θ
      let d := actualNativeCappedStripReferenceData E hE hEi p ε L hε
        (one_pos.trans_le hL) b hb r hr j K hK hKt R Y N lo k hlo hk hlok θ;
      ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),χ.toFun x ≠ 0 →
        (∀ i : Fin (m+1),|wkpBaseCoordinateCLM (d.native.P i) x| ≤
          (CP*((ε+μ^2)^((p-2)/2))*μ)*wkpBaseCoordinateCLM d.native.T x) ∧
        (∀ i l : Fin (m+1),|wkpBaseCoordinateCLM (d.native.R i l) x| ≤
          (CR*((ε+μ^2)^((p-2)/2))*(μ+1))*wkpBaseCoordinateCLM d.native.T x) := by
  letI : Fact (0 < m+1) := ⟨by omega⟩
  obtain ⟨CP,CR,hCP,hCR,hBound⟩ := exists_first_log_uniform_wide_reference_interval_primitive_bounds
    E (hE.of_le (by simp)) (hEi.of_le (by simp)) K hK hKt J0 J1 hJ1 r
      (hr.of_le (by simp)) p theta D B hp htheta hthetaD hD
  refine ⟨CP,CR,hCP,hCR,?_⟩
  intro b hb hbc hlog μ ε L hμ hμB hε hL R0 R hRR N lo k hlo hk hlok hkR0 θ χ hθ hgeo Dom Y d
  have hRaw := actual_native_capped_strip_reference_core E hE hEi p ε L hε
    (one_pos.trans_le hL) b hb r hr j K hK hKt R Y N lo k hlo hk hlok θ R0 hRR hkR0
  filter_upwards [hRaw,hgeo,hlog,nativeWindowCoordinates_actual_core_rows Dom θ V hV hθ] with x hx hg hbX hy
  intro hχx
  obtain ⟨hxK,hBand⟩ := hg hχx
  rcases hy (hKV hxK) with ⟨hY,hDY⟩
  have hθx : θ.toFun x=1 := hθ (hKV hxK)
  have hDθ : ∀ l,PDE.partialDeriv l θ.toFun x=0 := by
    intro l
    have he : θ.toFun =ᶠ[nhds x] fun _ => (1 : ℝ) :=
      Filter.eventually_of_mem (hV.mem_nhds (hKV hxK)) (fun y hy => hθ hy)
    have hdf : fderiv ℝ θ.toFun x=0 :=
      he.fderiv_eq.trans (hasFDerivAt_const (1 : ℝ) x).fderiv
    change fderiv ℝ θ.toFun x (EuclideanSpace.single l 1)=0
    exact congrArg (fun A : EuclideanSpace ℝ (Fin (m+1)) →L[ℝ] ℝ =>
      A (EuclideanSpace.single l 1)) hdf
  have hYK : Y.val (baseIndex (m+1) 1) x ∈ K := by rw [hY];exact hxK
  rcases hx hYK hθx hDθ hDY with ⟨hP,hR,hT,_hDT,_hchain,_hcurl⟩
  have hbnd := hBound b hb μ ε L hμ hμB hε hL x hxK (hbX hxK).1 (hbX hxK).2 j
    (N.val (baseIndex (m+1) 1) x) lo k hlok hBand
  constructor
  · intro i
    rw [hP i,hT,hY]
    exact hbnd.1 i
  · intro i l
    rw [hR i l,hT,hY]
    have hpos := hbnd.2 (EuclideanSpace.single l 1)
    have hv : ‖(EuclideanSpace.single l 1 : EuclideanSpace ℝ (Fin (m+1)))‖=1 := by simp
    rw [hv,mul_one] at hpos
    have hiNorm := PiLp.norm_apply_le
      (∫ t in k..min (max (N.val (baseIndex (m+1) 1) x) lo) k,
        fderiv ℝ (fun yy => cappedUnshiftedChartFlux E p ε L b
          (yy,r yy+t • EuclideanSpace.single j 1)) x (EuclideanSpace.single l 1)) i
    simp only [Real.norm_eq_abs] at hiNorm
    exact hiNorm.trans (by nlinarith only [hpos])

end WeightedCalderon.CriticalRegularity
