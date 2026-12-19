module

public import FirstLogActualSmallDatumNormalDecayBelow
public import HalfspaceLowerRecurrenceIteration

/-! First-log uniform adaptation (Codex AI) of the attributed
actual small-datum boundary positivity below any prescribed
positive starting-level ceiling. The genuine infinite lower iteration
is retained and every source recurrence input is derived as before.
The literal initial lower-measure hypothesis remains explicit.
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.Trace.HalfSpace
open PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal Sobolev ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option backward.isDefEq.respectTransparency false

theorem exists_first_log_uniform_small_datum_normal_boundary_positivity_below {m : ℕ}
    {q : ENNReal} (hq2 : 2 < q) (hqtop : q ≠ ⊤)
    (hq : q ≤ (if 2 < m+1 then SobolevSpace.Inequalities.pStar (m+1) 2 else 4 : NNReal))
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1))) (EuclideanSpace ℝ (Fin (m+1))))
    (hE : ContDiff ℝ ∞ (fun x => E x)) (hEi : ContDiff ℝ ∞ (fun y => E.symm y))
    (K V : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K) (hKt : K ⊆ E.target)
    (hV : IsOpen V) (hKV : K ⊆ V)
    (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hf : ContDiff ℝ ∞ f)
    (J0 J1 : ℝ) (hJ1 : 0≤J1)
    (p B0 : ℝ) (hp : 1 < p) (τ : ℝ) (hτ : 0<τ) :
    ∃ Cg κ κstart δ0 Cscale η0 : ℝ,0 < Cg ∧ 0 < κ ∧ κ < κstart ∧ κstart≤τ ∧
      0 < δ0 ∧ δ0 ≤ 1 ∧ 0 < Cscale ∧ 0 < η0 ∧
      ∀ (b : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hb : ContDiff ℝ ∞ b),
      HasCompactSupport b →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x∈K →
        |b (E.symm x)|≤J0 ∧ ‖gradient b (E.symm x)‖≤J1) →
      ∀ μ ε L : ℝ,0 < μ → μ ≤ B0 → 0 < ε → 1 ≤ L →
      ∀ (θ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ)),
      EqOn (fun x => θ x) (fun _ => 1) V →
      ∀ (W H : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1))),
      ((wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1 ≤ 2) H) :
        EuclideanSpace ℝ (Fin (m+1)) → ℝ)
          =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] f) →
      ∀ (J : EuclideanSpace ℝ (Fin (m+1))×EuclideanSpace ℝ (Fin (m+1)) →
          EuclideanSpace ℝ (Fin (m+1)))
        (CJ : ℝ≥0) (Q S : Fin (m+1) → WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
        (A B : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
        (GQ GS : Fin (m+1) → Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1))),
      NativeFullNormalRowSystemOn E p ε L b K θ W H J CJ Q S A B GQ GS →
      let D : Opens (EuclideanSpace ℝ (Fin (m+1))) :=
        ⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩
      let Pfield := nativeH1GradientField D (W+H);
      ∀ (z : EuclideanSpace ℝ (Fin m)) (R0 : ℝ),0 < R0 → R0 ≤ 1/2 → R0 ≤ μ/Cscale →
      ball (joinTangentialNormal (z,0)) (2*R0) ⊆ K →
      (∀ i : Fin (m+1),i ≠ Fin.last m →
        ⟪chartGradientMap E (joinTangentialNormal (z,0)) (EuclideanSpace.single i 1),
          chartGradientMap E (joinTangentialNormal (z,0))
            (EuclideanSpace.single (Fin.last m) 1)⟫_ℝ=0) →
      ‖smoothTangentDatumField f (Fin.last m) (joinTangentialNormal (z,0))‖ ≤ δ0*μ/(4*Cg) →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x ∈ ball (joinTangentialNormal (z,0)) (2*R0) → nativeFluxOwnLoad Q x=0) →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x ∈ ball (joinTangentialNormal (z,0)) R0 →
        ‖chartGradientMap E x (Pfield.val (baseIndex (m+1) 1) x)‖ ≤ μ) →
      let N := partialDerivCLM (Fin.last m) (W+H);
      ((2*R0)^(m+1))⁻¹*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
        (ball (joinTangentialNormal (z,0)) R0 ∩ {x | wkpBaseCoordinateCLM N x < κstart*μ}) ≤ η0 →
      ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x ∈ ball (joinTangentialNormal (z,0)) (R0/2) →
          κ*μ ≤ wkpBaseCoordinateCLM N x := by
  obtain ⟨Cg,a,D0,δ0,Cscale,C,hCg,ha,haD,hD0,hD0τ,hδ0,hδ01,hCscale,hC,hDecay⟩ :=
    exists_first_log_uniform_small_datum_normal_ball_decay_below hq2.le hqtop hq
      E hE hEi K V hK hKt hV hKV f hf J0 J1 hJ1 p B0 hp τ hτ
  let κ := (a+D0)/2
  let κstart := (κ+D0)/2
  have hκ : 0 < κ := by dsimp only [κ];positivity
  have haκ : a ≤ κ := by dsimp only [κ];linarith only [haD]
  have hκκ : κ < κstart := by dsimp only [κstart,κ];linarith only [haD]
  have hκD : κstart ≤ D0 := by dsimp only [κstart,κ];linarith only [haD]
  have hqr : (2 : ℝ) < q.toReal := by
    exact_mod_cast (ENNReal.toReal_lt_toReal ENNReal.ofNat_ne_top hqtop).mpr hq2
  have ht : 1 < q.toReal/2 := by linarith
  obtain ⟨η0,hη0,hIter⟩ := exists_halfspace_lower_recurrence_positivity_threshold
    C (q.toReal/2) κ κstart hC ht hκκ
  refine ⟨Cg,κ,κstart,δ0,Cscale,η0,hCg,hκ,hκκ,hκD.trans hD0τ,hδ0,hδ01,hCscale,hη0,?_⟩
  intro b hb hbc hlog μ ε L hμ hμB hε hL θ hθ W H hH J CJ Q S A B GQ GS hsys D Pfield
    z R0 hR0 hRhalf hRadius hballK hOrth hSmall hOwn hupper N hsmall
  let P := joinTangentialNormal (z,0)
  apply hIter P R0 μ hR0 hμ N ?_ hsmall
  intro r ρ k h hr hrρ hρR hLowH hhk hkHigh
  have haμ : a*μ ≤ κ*μ := mul_le_mul_of_nonneg_right haκ hμ.le
  have haH : a*μ ≤ h := haμ.trans hLowH
  have hκμ : 0 < κ*μ := mul_pos hκ hμ
  have hk : 0 ≤ k := by linarith only [hκμ,hLowH,hhk]
  have hkD : k ≤ D0*μ := hkHigh.trans (mul_le_mul_of_nonneg_right hκD hμ.le)
  exact hDecay b hb hbc hlog μ ε L hμ hμB hε hL θ hθ W H hH J CJ Q S A B GQ GS hsys
    z R0 hR0 hRhalf hRadius hballK hOrth hSmall hOwn hupper
    (a*μ) k r ρ h (mul_nonneg ha.le hμ.le) hk (haH.trans hhk.le)
    le_rfl hkD hr hrρ hρR haH hhk

end WeightedCalderon.CriticalRegularity
