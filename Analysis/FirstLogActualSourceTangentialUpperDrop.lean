module

public import FirstLogActualSourceTangentialHighLevels
public import FirstLogActualSourceTangentialSmallMeasureDrop

/-! First-log uniform adaptation by Codex AI; the following attributed source proof is retained.
 Actual source-native tangential upper drop with NO supplied initial small-set condition. Genuine source energy, the real smooth-datum H10 tail and exterior Poincare construct finite high-level initialization. The retained-height source recurrence and actual superlinear iteration supply a terminal-height-independent small-set threshold. Their composition constructs ONE positive radius and strict terminal level before all caps/states/amplitudes/components/centers. No assumed test/energy/recurrence/initialization/continuity or reflected tangential PDE. The displayed raw source row system, local physical/component cap, smooth face bound and own-load core remain explicit. Large-tangential-datum branch and original closure regularity are separate. Codex AI, with attributed actual native source/Poincare and pinned De Giorgi reuse. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.Trace.HalfSpace
open PDE.Elliptic.Regularity.Quasilinear SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal NNReal Sobolev ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option backward.isDefEq.respectTransparency false

theorem exists_first_log_uniform_source_tangential_upper_drop {m : ℕ}
    {q : ENNReal} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < m+1 then SobolevSpace.Inequalities.pStar (m+1) 2 else 4 : NNReal))
    (hqtop : q ≠ (⊤ : ENNReal))
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1)))
      (EuclideanSpace ℝ (Fin (m+1))))
    (hE : ContDiff ℝ 2 (fun x => E x)) (hEi : ContDiff ℝ 2 (fun y => E.symm y))
    (K V : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K)
    (hKt : K ⊆ E.target) (hV : IsOpen V) (hKV : K ⊆ V)
    (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hf : ContDiff ℝ ∞ f)
    (J0 J1 : ℝ) (hJ1 : 0≤J1)
    (p B0 a : ℝ) (hp : 1 < p) (ha : 0 < a)
    (Hamp : ℝ) (haH : a < Hamp) :
    ∃ δ k : ℝ,0 < δ ∧ a ≤ k ∧ k < Hamp ∧
      ∀ (b : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hb : ContDiff ℝ ∞ b),
      HasCompactSupport b →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x∈K →
        |b (E.symm x)|≤J0 ∧ ‖gradient b (E.symm x)‖≤J1) →
      ∀ μ ε L : ℝ,(hμ : 0 < μ) → μ ≤ B0 → 0 < ε → 1 ≤ L →
      ∀ (θ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤),
      EqOn θ.toFun (fun _ => 1) V →
      ∀ W H : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)),
      lowerOrderCLM (by omega : 1 ≤ 2) W ∈
        (h10SubmoduleOn (n := m+1) (Ω := HalfSpace.upper (m+1))).toSubmodule →
      ((wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1 ≤ 2) H) :
        EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] f) →
      ∀ (J : EuclideanSpace ℝ (Fin (m+1))×EuclideanSpace ℝ (Fin (m+1)) →
          EuclideanSpace ℝ (Fin (m+1))) (CJ : ℝ≥0)
        (Q S : Fin (m+1) → WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
        (A B : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
        (GQ GS : Fin (m+1) → Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1))),
      NativeAllGradientRowSystemOn E p ε L b K θ W H J CJ Q S A B GQ GS →
      ∀ l : Fin (m+1),l ≠ Fin.last m →
      ∀ (z : EuclideanSpace ℝ (Fin (m+1))),z ∈ HalfSpace.boundary (m+1) →
      ∀ R : ℝ,0 < R → R ≤ δ →
      ball z (2*R) ⊆ K →
      (∀ y : EuclideanSpace ℝ (Fin m),joinTangentialNormal (y,0) ∈ ball z (2*R) →
        PDE.partialDeriv l f (joinTangentialNormal (y,0)) ≤ a*μ) →
      let D : Opens (EuclideanSpace ℝ (Fin (m+1))) :=
        ⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩;
      let P := nativeH1GradientField D (W+H);
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ ball z (2*R) →
        ‖chartGradientMap E x (P.val (baseIndex (m+1) 1) x)‖ ≤ μ) →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x ∈ ball z (2*R) → nativeFluxOwnLoad Q x=0) →
      let N := partialDerivCLM l (W+H);
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ ball z (2*R) →
        wkpBaseCoordinateCLM N x ≤ Hamp*μ) →
      ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ ball z (R/2) →
        wkpBaseCoordinateCLM N x ≤ k*μ := by
  classical
  letI : Fact (0 < m+1) := ⟨by omega⟩
  obtain ⟨δs,hδs,hDrop⟩ := exists_first_log_uniform_source_tangential_small_measure_upper_drop
    hq2 hq hqtop E hE hEi K V hK hKt hV hKV f hf J0 J1 hJ1 p B0 a hp ha
  obtain ⟨R0,k0,hR0,hak0,hk0H,hR0eq,hInit⟩ :=
    exists_first_log_uniform_source_tangential_high_level_small_measure
      E hE hEi K V hK hKt hV hKV f hf J0 J1 hJ1 p B0 a hp ha Hamp δs haH hδs
  have hak : a ≤ (Hamp+k0)/2 := by linarith only [hak0,hk0H]
  have hkH : (Hamp+k0)/2 < Hamp := by linarith only [hk0H]
  refine ⟨R0,(Hamp+k0)/2,hR0,hak,hkH,?_⟩
  intro b hb hbc hlog μ ε L hμ hμB hε hL θ hθ W H hW hH J CJ Q S A Bmat GQ GS hsys
    l hl z hz R hR hRR0 hBall hdatum Dom P hupper hzero N hNupper
  have hinit := hInit b hb hbc hlog μ ε L hμ hμB hε hL θ hθ W H hW hH J CJ Q S A Bmat GQ GS hsys
    l hl z hz R hR hRR0 hBall hdatum hupper hzero hNupper
  let Z : ℝ := ((2*R)^(m+1))⁻¹
  have hPow : 0 < (2*R)^(m+1) := pow_pos (by positivity) _
  have hZ : 0 ≤ Z := inv_nonneg.mpr hPow.le
  have hRpow : R^(m+1) ≤ (2*R)^(m+1) :=
    pow_le_pow_left₀ hR.le (by linarith only [hR.le]) _
  have hratio : Z*R^(m+1) ≤ 1 := calc
    _ ≤ Z*(2*R)^(m+1) := mul_le_mul_of_nonneg_left hRpow hZ
    _ = 1 := inv_mul_cancel₀ hPow.ne'
  have hsmall : Z*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
      (ball z R ∩ {x | k0*μ < wkpBaseCoordinateCLM N x}) ≤ δs := calc
    _ ≤ Z*(δs*R^(m+1)) := mul_le_mul_of_nonneg_left hinit hZ
    _ = δs*(Z*R^(m+1)) := by ring
    _ ≤ δs*1 := mul_le_mul_of_nonneg_left hratio hδs.le
    _ = δs := mul_one _
  have hRgap : R ≤ Hamp-k0 := by simpa only [hR0eq] using hRR0
  have hB : ball z R ⊆ ball z (2*R) := ball_subset_ball (by linarith only [hR.le])
  exact hDrop Hamp k0 hak0 hk0H b hb hbc hlog μ ε L hμ hμB hε hL θ hθ W H hW hH
    J CJ Q S A Bmat GQ GS hsys l hl z hz R hR hRgap (hB.trans hBall)
    (fun y hy => hdatum y (hB hy))
    (hupper.mono (fun x hx hy => hx (hB hy)))
    (hzero.mono (fun x hx hy => hx (hB hy)))
    (hNupper.mono (fun x hx hy => hx (hB hy))) hsmall

end WeightedCalderon.CriticalRegularity
