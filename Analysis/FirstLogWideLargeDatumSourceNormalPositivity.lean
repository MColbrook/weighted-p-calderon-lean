module
public import FirstLogLargeDatumSourceNormalPositivity
public import HalfspaceLowerRecurrenceIteration

/-! First-log uniform adaptation by Codex AI of the attributed source proof.
 Actual large-datum conditional positivity at its OWN normal amplitude mu with FIXED wider all-component cap Dcap*mu. The complete accepted actual source iteration is specialized at nu=Dcap*mu, datum ratio aDatum/Dcap and positive level tau/Dcap. All constants precede caps/states/mu; the literal true initial lower-set measure is retained. No normal collar or recurrence certificate is assumed. Adapted with attribution from FirstLogLargeDatumSourceNormalPositivity, Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.Trace.HalfSpace
open SobolevSpace.GraphSpace.DifferenceQuotient PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal Sobolev ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option backward.isDefEq.respectTransparency false

theorem exists_first_log_uniform_wide_large_datum_source_normal_boundary_positivity {m : ℕ}
    {q : ENNReal} (hq2 : 2 < q) (hqtop : q ≠ ⊤)
    (hq : q ≤ (if 2 < m+1 then SobolevSpace.Inequalities.pStar (m+1) 2 else 4 : NNReal))
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1))) (EuclideanSpace ℝ (Fin (m+1))))
    (hE : ContDiff ℝ ∞ (fun x => E x)) (hEi : ContDiff ℝ ∞ (fun y => E.symm y))
    (K V : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K) (hKt : K ⊆ E.target)
    (hV : IsOpen V) (hKV : K ⊆ V)
    (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hf : ContDiff ℝ ∞ f)
    (J0 J1 : ℝ) (hJ1 : 0≤J1)
    (p B0 aDatum τ Dcap : ℝ) (hp : 1 < p) (hDcap : 1≤Dcap)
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
          |wkpBaseCoordinateCLM (partialDerivCLM i (W+H)) x| ≤ Dcap*μ) →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x ∈ ball P (4*R0) → nativeFluxOwnLoad Q x=0) →
      let N := partialDerivCLM (Fin.last m) (W+H);
      ((2*R0)^(m+1))⁻¹*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
        (ball P R0 ∩ {x | wkpBaseCoordinateCLM N x < κstart*μ}) ≤ η0 →
      ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x ∈ ball P (R0/2) → κ*μ ≤ wkpBaseCoordinateCLM N x := by
  have hDpos : 0<Dcap := lt_of_lt_of_le zero_lt_one hDcap
  obtain ⟨κ0,κstart0,Cscale,η0,hκ0,hκ0s,hκsτ,hCscale,hη0,hPositive⟩ :=
    exists_first_log_uniform_large_datum_source_normal_boundary_positivity hq2 hqtop hq
      E hE hEi K V hK hKt hV hKV f hf J0 J1 hJ1 p (Dcap*B0)
        (aDatum/Dcap) (τ/Dcap) hp (div_pos haDatum hDpos) (div_pos hτ hDpos)
  have hκ : 0<κ0*Dcap := mul_pos hκ0 hDpos
  have hκs : κ0*Dcap<κstart0*Dcap := mul_lt_mul_of_pos_right hκ0s hDpos
  have hsτ : κstart0*Dcap<τ := (lt_div_iff₀ hDpos).mp hκsτ
  refine ⟨κ0*Dcap,κstart0*Dcap,Cscale,η0,hκ,hκs,hsτ,hCscale,hη0,?_⟩
  intro b hb hbc hlog μ ε L hμ hμB hε hL θ hθ W H hW hH J CJ Q S A B GQ GS hsys
    z R0 hR hRquarter hscale P hBall hLarge hCap hOwn N hsmall
  have hμν : μ≤Dcap*μ := by nlinarith only [hDcap,hμ]
  have hlevel : (aDatum/Dcap)*(Dcap*μ)=aDatum*μ := by field_simp <;> ring
  have hLargeν : (aDatum/Dcap)*(Dcap*μ) ≤
      ‖smoothTangentDatumField f (Fin.last m) P‖ := by rw [hlevel];exact hLarge
  have hsmallν : ((2*R0)^(m+1))⁻¹*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
      (ball P R0 ∩ {x | wkpBaseCoordinateCLM N x < κstart0*(Dcap*μ)}) ≤ η0 := by
    simpa only [mul_assoc] using hsmall
  have hpos := hPositive b hb hbc hlog (Dcap*μ) ε L (mul_pos hDpos hμ)
    (mul_le_mul_of_nonneg_left hμB hDpos.le) hε hL θ hθ W H hW hH J CJ Q S A B GQ GS
      hsys z R0 hR hRquarter (hscale.trans hμν) hBall hLargeν hCap hOwn hsmallν
  simpa only [mul_assoc] using hpos

end WeightedCalderon.CriticalRegularity
