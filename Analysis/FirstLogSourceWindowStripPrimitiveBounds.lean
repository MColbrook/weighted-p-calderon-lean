module
public import FirstLogActualCappedStripPrimitiveBounds
public import NativeWindowCoordinates
/-! First-log family adapter of SourceWindowStripPrimitiveBounds (Codex AI).
Constants precede the coefficient. The actual window germ proves native core rows;
physical-domain coefficient budgets enter only through the stated AE inverse-chart budget.
No coefficient derivative above first order, primitive estimate or trace certificate is supplied. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open PDE.Analysis.Operator PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal Sobolev ContDiff Distributions Topology InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 28000000
set_option backward.isDefEq.respectTransparency false

theorem exists_first_log_uniform_source_window_strip_primitive_bounds {m : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1))) (EuclideanSpace ℝ (Fin (m+1))))
    (hE : ContDiff ℝ ∞ (fun x => E x)) (hEi : ContDiff ℝ ∞ (fun y => E.symm y))
    (K : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K) (hKt : K ⊆ E.target)
    (V : Set (EuclideanSpace ℝ (Fin (m+1)))) (hV : IsOpen V) (hKV : K ⊆ V)
    (J0 J1 : ℝ) (hJ1 : 0≤J1)
    (r : EuclideanSpace ℝ (Fin (m+1)) → EuclideanSpace ℝ (Fin (m+1))) (hr : ContDiff ℝ ∞ r)
    (j : Fin (m+1)) (p B a c Cg D : ℝ) (hp : 1 < p)
    (ha : 0 < a) (hc : 0 < c) (hCg : 0 < Cg) (hD : 0 < D) :
    ∃ CP CR : ℝ,0 < CP ∧ 0 < CR ∧
      ∀ (b : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hb : ContDiff ℝ ∞ b),
      ∀ (μ ε L δ : ℝ) (hμ : 0 < μ) (hμB : μ ≤ B) (hε : 0 < ε) (hL : 1 ≤ L)
        (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hδsmall : δ ≤ a*c/2),
      ∀ (R0 R : ℝ) (hRR : R0 < R)
        (A0 : EuclideanSpace ℝ (Fin (m+1)) →L[ℝ] EuclideanSpace ℝ (Fin (m+1))),
      ‖A0‖ ≤ Cg → c ≤ ‖A0 (EuclideanSpace.single j 1)‖ →
      (∀ i : Fin (m+1),i ≠ j → ⟪A0 (EuclideanSpace.single i 1),A0 (EuclideanSpace.single j 1)⟫_ℝ=0) →
      ∀ (N : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
        (lo k : ℝ) (hlo : 0 ≤ lo) (hk : 0 ≤ k) (hlok : lo ≤ k),
      a*μ ≤ lo → k ≤ D*μ → k ≤ R0 →
      ∀ (θ χ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ)),
      EqOn (fun x => θ x) (fun _ => 1) V →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x∈K →
        |b (E.symm x)|≤J0 ∧ ‖gradient b (E.symm x)‖≤J1) →

      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),χ.toFun x ≠ 0 →
        x ∈ K ∧ ‖chartGradientMap E x‖ ≤ Cg ∧
        ‖r x‖ ≤ δ*μ/(2*Cg) ∧ ‖chartGradientMap E x-A0‖ ≤ δ/(2*D) ∧
        ‖chartGradientMap E x (r x+lo • EuclideanSpace.single j 1)‖ ≤ μ ∧
        ‖chartGradientMap E x (r x+k • EuclideanSpace.single j 1)‖ ≤ μ) →
      let D0 : Opens (EuclideanSpace ℝ (Fin (m+1))) := ⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩
      let Y := nativeWindowCoordinates D0 θ
      let d := actualNativeCappedStripReferenceData E hE hEi p ε L hε
        (one_pos.trans_le hL) b hb r hr j K hK hKt R Y N lo k hlo hk hlok θ
      ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),χ.toFun x ≠ 0 →
        ∀ i : Fin (m+1),i ≠ j →
          |wkpBaseCoordinateCLM (d.native.P i) x| ≤
            (CP*δ^(min 1 (p-1))*((ε+μ^2)^((p-2)/2))*μ)*wkpBaseCoordinateCLM d.native.T x ∧
          ∀ l : Fin (m+1),|wkpBaseCoordinateCLM (d.native.R i l) x| ≤
            (CR*((ε+μ^2)^((p-2)/2))*(μ+1))*wkpBaseCoordinateCLM d.native.T x := by

  obtain ⟨CP,CR,hCP,hCR,hBounds⟩ := exists_first_log_uniform_capped_native_strip_primitive_bounds
    E hE hEi K hK hKt J0 J1 hJ1 r hr j p B a c Cg D hp ha hc hCg hD
  refine ⟨CP,CR,hCP,hCR,?_⟩
  intro b hb μ ε L δ hμ hμB hε hL hδ hδ1 hδsmall R0 R hRR A0 hA0 hNormal hOrth
    N lo k hlo hk hlok hLow hkD hkR0 θ χ hθ hlog hgeo
  let D0 : Opens (EuclideanSpace ℝ (Fin (m+1))) := ⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩
  let Y := nativeWindowCoordinates D0 θ
  apply hBounds b hb μ ε L δ hμ hμB hε hL hδ hδ1 hδsmall R0 R hRR A0 hA0 hNormal hOrth
    Y N lo k hlo hk hlok hLow hkD hkR0 θ χ
  filter_upwards [hgeo,hlog,nativeWindowCoordinates_actual_core_rows D0 θ V hV hθ] with x hg hbX hy
  intro hχx
  rcases hg hχx with ⟨hx,hgeoX⟩
  rcases hy (hKV hx) with ⟨hY,hDY⟩
  have hθx : θ.toFun x=1 := hθ (hKV hx)
  have hDθ : ∀ l,PDE.partialDeriv l θ.toFun x=0 := by
    intro l
    have he : θ.toFun =ᶠ[nhds x] fun _ => (1 : ℝ) :=
      Filter.eventually_of_mem (hV.mem_nhds (hKV hx)) (fun y hy => hθ hy)
    have hdf : fderiv ℝ θ.toFun x=0 :=
      he.fderiv_eq.trans (hasFDerivAt_const (1 : ℝ) x).fderiv
    change fderiv ℝ θ.toFun x (EuclideanSpace.single l 1)=0
    exact congrArg (fun L : EuclideanSpace ℝ (Fin (m+1)) →L[ℝ] ℝ =>
      L (EuclideanSpace.single l 1)) hdf
  have hYX : Y.val (baseIndex (m+1) 1) x=x := hY
  rcases hbX hx with ⟨hb0,hb1⟩
  refine ⟨?_,?_,?_,hθx,hDθ,hDY,?_⟩
  · rw [hYX]
    exact hx
  · rw [hYX]
    exact hb0
  · rw [hYX]
    exact hb1
  · rw [hYX]
    exact hgeoX

end WeightedCalderon.CriticalRegularity
