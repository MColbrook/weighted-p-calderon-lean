module
public import FirstLogLargeDatumSourceNormalBallDecay
public import HalfspaceLowerRecurrenceIteration

/-! First-log uniform adaptation by Codex AI of the attributed
genuine large-center conditional NORMAL positivity from the actual weak source.
The true large datum constructs all parameter/primitive bounds, actual radial
cutoffs and the EVERY-nested-radius recurrence. Infinite genuine iteration
constructs one threshold before every original cap, amplitude, state and radius.
The literal initial lower-set smallness remains explicit. No reflected tangent
PDE, unknown-gradient collar premise, cap-dependent classical modulus or closure
regularity is supplied. Author: Codex AI; actual
infinite recurrence proof reused with attribution from the imported source. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.Trace.HalfSpace
open SobolevSpace.GraphSpace.DifferenceQuotient PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal Sobolev ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option backward.isDefEq.respectTransparency false

theorem exists_first_log_uniform_large_datum_source_normal_boundary_positivity {m : ℕ}
    {q : ENNReal} (hq2 : 2 < q) (hqtop : q ≠ ⊤)
    (hq : q ≤ (if 2 < m+1 then SobolevSpace.Inequalities.pStar (m+1) 2 else 4 : NNReal))
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1))) (EuclideanSpace ℝ (Fin (m+1))))
    (hE : ContDiff ℝ ∞ (fun x => E x)) (hEi : ContDiff ℝ ∞ (fun y => E.symm y))
    (K V : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K) (hKt : K ⊆ E.target)
    (hV : IsOpen V) (hKV : K ⊆ V)
    (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hf : ContDiff ℝ ∞ f)
    (J0 J1 : ℝ) (hJ1 : 0≤J1)
    (p B0 aDatum τ : ℝ) (hp : 1 < p)
    (haDatum : 0 < aDatum) (hτ : 0 < τ)
    :
    ∃ κ κstart Cscale η0 : ℝ,0 < κ ∧ κ < κstart ∧ κstart < τ ∧ 0 < Cscale ∧ 0 < η0 ∧
      ∀ (b : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hb : ContDiff ℝ ∞ b),
      HasCompactSupport b →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x∈K →
        |b (E.symm x)|≤J0 ∧ ‖gradient b (E.symm x)‖≤J1) →
      ∀ (μ ε L : ℝ) (hμ : 0 < μ),μ ≤ B0 → (hε : 0 < ε) → (hL : 1 ≤ L) →
      ∀ (θ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ)),
      EqOn θ.toFun (fun _ => 1) V →
      ∀ (W H : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1))),
      lowerOrderCLM (by omega : 1 ≤ 2) W ∈
        (h10SubmoduleOn (n := m+1) (Ω := HalfSpace.upper (m+1))).toSubmodule →
      ((wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1 ≤ 2) H) :
        EuclideanSpace ℝ (Fin (m+1)) → ℝ)
          =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] f) →
      ∀ (J : EuclideanSpace ℝ (Fin (m+1))×EuclideanSpace ℝ (Fin (m+1)) →
          EuclideanSpace ℝ (Fin (m+1)))
        (CJ : ℝ≥0) (Q S : Fin (m+1) → WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
        (A B : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
        (GQ GS : Fin (m+1) → Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1))),
      NativeFullNormalRowSystemOn E p ε L b K θ W H J CJ Q S A B GQ GS →
      ∀ (z : EuclideanSpace ℝ (Fin m)) (R0 : ℝ),0 < R0 → R0 ≤ 1/4 → Cscale*R0 ≤ μ →
      let P := joinTangentialNormal (z,0);
      ball P (4*R0) ⊆ K →
      aDatum*μ ≤ ‖smoothTangentDatumField f (Fin.last m) P‖ →
      (∀ i : Fin (m+1),∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x ∈ ball P (4*R0) →
          |wkpBaseCoordinateCLM (partialDerivCLM i (W+H)) x| ≤ μ) →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x ∈ ball P (4*R0) → nativeFluxOwnLoad Q x=0) →
      let N := partialDerivCLM (Fin.last m) (W+H);
      ((2*R0)^(m+1))⁻¹*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
        (ball P R0 ∩ {x | wkpBaseCoordinateCLM N x < κstart*μ}) ≤ η0 →
      ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x ∈ ball P (R0/2) → κ*μ ≤ wkpBaseCoordinateCLM N x := by
  obtain ⟨Cscale,C,hCscale,hC,hDecay⟩ :=
    exists_first_log_uniform_large_datum_source_normal_ball_measure_decay hq2.le hqtop hq
      E hE hEi K V hK hKt hV hKV f hf J0 J1 hJ1 p B0 aDatum (τ/8) τ hp
        haDatum (by positivity) hτ
  let κ : ℝ := τ/4
  let κstart : ℝ := 3*τ/8
  have hκ : 0 < κ := by dsimp only [κ];positivity
  have hκκ : κ < κstart := by dsimp only [κ,κstart];linarith only [hτ]
  have hκτ : κstart < τ := by dsimp only [κstart];linarith only [hτ]
  have haκ : τ/8 ≤ κ := by dsimp only [κ];linarith only [hτ]
  have hqr : (2 : ℝ) < q.toReal := by
    exact_mod_cast (ENNReal.toReal_lt_toReal ENNReal.ofNat_ne_top hqtop).mpr hq2
  have ht : 1 < q.toReal/2 := by linarith only [hqr]
  obtain ⟨η0,hη0,hIter⟩ := exists_halfspace_lower_recurrence_positivity_threshold
    C (q.toReal/2) κ κstart hC ht hκκ
  refine ⟨κ,κstart,Cscale,η0,hκ,hκκ,hκτ,hCscale,hη0,?_⟩
  intro b hb hbc hlog μ ε L hμ hμB hε hL θ hθ W H hW hH J CJ Q S A B GQ GS hsys
    z R0 hR hRquarter hscale P hBall hLarge hCap hOwn N hsmall
  apply hIter P R0 μ hR hμ N ?_ hsmall
  intro r ρ k h hr hrρ hρR hLowH hhk hkHigh
  have haH : (τ/8)*μ ≤ h :=
    (mul_le_mul_of_nonneg_right haκ hμ.le).trans hLowH
  have hkD : k ≤ τ*μ :=
    hkHigh.trans (mul_le_mul_of_nonneg_right hκτ.le hμ.le)
  exact hDecay b hb hbc hlog μ ε L hμ hμB hε hL θ hθ W H hW hH J CJ Q S A B GQ GS hsys
    z R0 hR hRquarter hscale hBall hLarge hCap hOwn
      ((τ/8)*μ) h k r ρ (by positivity) le_rfl haH hhk hkD hr hrρ hρR

end WeightedCalderon.CriticalRegularity
