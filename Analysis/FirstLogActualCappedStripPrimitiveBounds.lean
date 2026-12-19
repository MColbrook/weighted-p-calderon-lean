module

public import NativeCappedStripReferenceCore
public import FirstLogCappedTangentReferenceStripBound
public import FirstLogCappedReferencePositionStripBound

/-! FIRST-log uniform ACTUAL native primitive bounds. Genuine raw reference extension, native H1 primitive, exact original Piola integral and strip height retained. Only b/Db at genuine inverse native-position points join the literal geometric core. CP/CR before ALL logs/caps/states; no outside budget/Hessian, supplied primitive bound or trace. Attributed ActualCappedStripPrimitiveBounds. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open PDE.Analysis.Operator PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal Sobolev ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option backward.isDefEq.respectTransparency false

theorem exists_first_log_uniform_capped_native_strip_primitive_bounds {m : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1))) (EuclideanSpace ℝ (Fin (m+1))))
    (hE : ContDiff ℝ ∞ (fun x => E x)) (hEi : ContDiff ℝ ∞ (fun y => E.symm y))
    (K : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K) (hKt : K ⊆ E.target)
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
      ∀ (Y : W^{1,2}((⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩ :
        Opens (EuclideanSpace ℝ (Fin (m+1)))); EuclideanSpace ℝ (Fin (m+1))))
        (N : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
        (lo k : ℝ) (hlo : 0 ≤ lo) (hk : 0 ≤ k) (hlok : lo ≤ k),
      a*μ ≤ lo → k ≤ D*μ → k ≤ R0 →
      ∀ (θ χ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ)),
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),χ.toFun x ≠ 0 →
        Y.val (baseIndex (m+1) 1) x ∈ K ∧
        |b (E.symm (Y.val (baseIndex (m+1) 1) x))|≤J0 ∧
        ‖gradient b (E.symm (Y.val (baseIndex (m+1) 1) x))‖≤J1 ∧ θ.toFun x=1 ∧
        (∀ l,PDE.partialDeriv l θ.toFun x=0) ∧
        (∀ l,Y.val (singleDerivIndex (m+1) l) x=EuclideanSpace.single l 1) ∧
        ‖chartGradientMap E (Y.val (baseIndex (m+1) 1) x)‖ ≤ Cg ∧
        ‖r (Y.val (baseIndex (m+1) 1) x)‖ ≤ δ*μ/(2*Cg) ∧
        ‖chartGradientMap E (Y.val (baseIndex (m+1) 1) x)-A0‖ ≤ δ/(2*D) ∧
        ‖chartGradientMap E (Y.val (baseIndex (m+1) 1) x)
          (r (Y.val (baseIndex (m+1) 1) x)+lo • EuclideanSpace.single j 1)‖ ≤ μ ∧
        ‖chartGradientMap E (Y.val (baseIndex (m+1) 1) x)
          (r (Y.val (baseIndex (m+1) 1) x)+k • EuclideanSpace.single j 1)‖ ≤ μ) →
      let d := actualNativeCappedStripReferenceData E hE hEi p ε L hε
        (one_pos.trans_le hL) b hb r hr j K hK hKt R Y N lo k hlo hk hlok θ
      ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),χ.toFun x ≠ 0 →
        ∀ i : Fin (m+1),i ≠ j →
          |wkpBaseCoordinateCLM (d.native.P i) x| ≤
            (CP*δ^(min 1 (p-1))*((ε+μ^2)^((p-2)/2))*μ)*wkpBaseCoordinateCLM d.native.T x ∧
          ∀ l : Fin (m+1),|wkpBaseCoordinateCLM (d.native.R i l) x| ≤
            (CR*((ε+μ^2)^((p-2)/2))*(μ+1))*wkpBaseCoordinateCLM d.native.T x := by
  letI : Fact (0 < m+1) := ⟨Nat.succ_pos m⟩
  obtain ⟨CP,hCP,hState⟩ := exists_first_log_uniform_capped_tangent_reference_strip_primitive_bound
    E (hE.of_le (by simp)) (hEi.of_le (by simp)) K hK hKt J0 J1 hJ1 p B Cg D hp hCg hD
  obtain ⟨CR,hCR,hPosition⟩ := exists_first_log_uniform_capped_reference_position_strip_bound
    E (hE.of_le (by simp)) (hEi.of_le (by simp)) K hK hKt J0 J1 hJ1 r
      (hr.of_le (by simp)) p B a c Cg D hp ha hc hCg hD
  refine ⟨CP,CR,hCP,hCR,?_⟩
  intro b hb μ ε L δ hμ hμB hε hL hδ hδ1 hδsmall R0 R hRR A0 hA0 hNormal hOrth
    Y N lo k hlo hk hlok hLow hkD hkR0 θ χ hcore
  let hLp : 0 < L := one_pos.trans_le hL
  let d := actualNativeCappedStripReferenceData E hE hEi p ε L hε hLp
    b hb r hr j K hK hKt R Y N lo k hlo hk hlok θ
  have hRaw := actual_native_capped_strip_reference_core E hE hEi p ε L hε hLp
    b hb r hr j K hK hKt R Y N lo k hlo hk hlok θ R0 hRR hkR0
  filter_upwards [hRaw,hcore] with x hx hcX
  intro hχx i hi
  rcases hcX hχx with ⟨hy,hb0,hb1,hθ,hdθ,hbasis,hM,hrval,hdiff,hqlo,hqk⟩
  rcases hx hy hθ hdθ hbasis with ⟨hP,hR,hT,_hDT,_hchain,_hcurl⟩
  constructor
  · rw [hP i,hT]
    exact hState b hb μ ε L δ hμ hμB hε hL hδ hδ1
      (Y.val (baseIndex (m+1) 1) x) hy hb0 hb1 A0 (r (Y.val (baseIndex (m+1) 1) x))
      i j (N.val (baseIndex (m+1) 1) x) lo k
        hM hA0 (hOrth i hi) hrval hdiff hlo hlok hkD hqlo hqk
  · intro l
    rw [hR i l,hT]
    have hpos := hPosition b hb μ ε L δ hμ hμB hε hL hδ hδsmall
      (Y.val (baseIndex (m+1) 1) x) hy hb0 hb1 j A0
      (N.val (baseIndex (m+1) 1) x) lo k hNormal hM hrval hdiff
        hLow hlok hkD hqlo hqk (EuclideanSpace.single l 1)
    have hv : ‖(EuclideanSpace.single l 1 : EuclideanSpace ℝ (Fin (m+1)))‖=1 := by
      simp only [EuclideanSpace.single,PiLp.norm_single,norm_one]
    rw [hv,mul_one] at hpos
    have hiNorm := PiLp.norm_apply_le
      (∫ t in k..min (max (N.val (baseIndex (m+1) 1) x) lo) k,
        fderiv ℝ (fun yy => cappedUnshiftedChartFlux E p ε L b
          (yy,r yy+t • EuclideanSpace.single j 1))
            (Y.val (baseIndex (m+1) 1) x) (EuclideanSpace.single l 1)) i
    simp only [Real.norm_eq_abs] at hiNorm
    exact hiNorm.trans (by nlinarith only [hpos])

end WeightedCalderon.CriticalRegularity
