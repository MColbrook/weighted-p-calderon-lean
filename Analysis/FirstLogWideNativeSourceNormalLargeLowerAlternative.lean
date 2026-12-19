module

public import FirstLogWideNativeNormalThresholdSystem
public import HalfspaceNormalLargeLowerAlternative

/-! First-log uniform adaptation by Codex AI of the attributed source proof.
 Genuine large-lower-set upper drop at the OWN normal amplitude mu under a FIXED wider all-component cap Dcap*mu. The actual all-H1 source equation and active coefficient/load bounds are derived by the fixed-ratio system; the separate actual normal cap controls the normalized upper bound. The accepted genuine halfspace normal high-level iteration is reused, never a reflected tangent PDE. Constants precede all cap/state/amplitude/radius choices. Author: Codex AI, adapted with attribution from NativeSourceNormalLargeLowerAlternative, Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.Trace.HalfSpace
open PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option backward.isDefEq.respectTransparency false

theorem exists_first_log_uniform_wide_native_normal_large_lower_set_drop {m : ℕ} [Fact (0 < m+1)]
    {q : ENNReal} (hq2 : 2<q)
    (hq : q≤(if 2 < m+1 then SobolevSpace.Inequalities.pStar (m+1) 2 else 4 : NNReal))
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1))) (EuclideanSpace ℝ (Fin (m+1))))
    (hE : ContDiff ℝ 2 (fun x => E x)) (hEi : ContDiff ℝ 2 (fun y => E.symm y))
    (K : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K) (hKt : K⊆E.target)
    (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (J0 J1 : ℝ) (hJ1 : 0≤J1)
    (p N H0 a β Dcap : ℝ) (hp : 1<p) (hH0 : 0≤H0) (hDcap : 1≤Dcap)
    (ha : 0<a) (ha1 : a<1) (hβ : 0<β) :
    ∃ Cscale k1 : ℝ,0<Cscale ∧ a<k1 ∧ k1<1 ∧
      ∀ (b : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hb : ContDiff ℝ ∞ b),
      HasCompactSupport b →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x∈K →
        |b (E.symm x)|≤J0 ∧ ‖gradient b (E.symm x)‖≤J1) →
      ∀ μ ε L : ℝ,0<μ → μ≤N → 0<ε → 1≤L →
      ∀ (ϑ χ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤)
        (W H : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)))
        (J : EuclideanSpace ℝ (Fin (m+1))×EuclideanSpace ℝ (Fin (m+1)) →
          EuclideanSpace ℝ (Fin (m+1)))
        (CJ : ℝ≥0) (Q S : Fin (m+1) → WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
        (A B : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
        (GQ GS : Fin (m+1) → Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1))),
      NativeFullNormalSystemOn E p ε L b K ϑ W H J CJ Q S A B GQ GS →
      lowerOrderCLM (by omega : 1≤2) W∈wkp0SubmoduleOn →
      ((wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1≤2) H) :
        EuclideanSpace ℝ (Fin (m+1)) → ℝ)
          =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] f) →
      (∀ l j,∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        |nativeTangentDatumRow H (Fin.last m) l j x|≤H0) →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),χ x=1 → nativeFluxOwnLoad Q x=0) →
      ∀ (P : EuclideanSpace ℝ (Fin m)) (R s : ℝ),
      0<R → R≤1/2 → R≤μ/Cscale → |s|≤1 →
      ball (joinTangentialNormal (P,0)) (2*R)⊆K →
      (∀ x∈ball (joinTangentialNormal (P,0)) (2*R),χ x=1) →
      (∀ i : Fin (m+1),∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x∈ball (joinTangentialNormal (P,0)) (2*R) →
          |wkpBaseCoordinateCLM (partialDerivCLM i (W+H)) x|≤Dcap*μ) →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x∈ball (joinTangentialNormal (P,0)) (2*R) →
          |wkpBaseCoordinateCLM (partialDerivCLM (Fin.last m) (W+H)) x|≤μ) →
      let U := (s/μ) • partialDerivCLM (Fin.last m) (W+H);
      β*R^(m+1)≤(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
        (ball (joinTangentialNormal (P,0)) R∩{x | wkpBaseCoordinateCLM U x≤a}) →
      ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x∈ball (joinTangentialNormal (P,0)) (R/2) → wkpBaseCoordinateCLM U x≤k1 := by
  classical
  obtain ⟨K0,α,Λ,M,hK0,hα,hΛ,hM,hSystem⟩ :=
    exists_first_log_uniform_wide_native_normal_threshold_system E hE hEi K hK hKt f hf hfc J0 J1 hJ1
      p N H0 a Dcap hp hH0 hDcap ha ha1.le
  obtain ⟨δ,k1,hδ,hak,hk1,hLarge⟩ :=
    exists_halfspace_normal_large_lower_set_upper_drop (m := m) hq2 hq
      α Λ β a hα hΛ hβ ha.le ha1
  let D : ℝ := max N 0+1
  let Cscale : ℝ := 2+M*D/δ
  have hD : 0<D := by dsimp only [D];positivity
  have hCscale : 0<Cscale := by dsimp only [Cscale];positivity
  have hCs2 : 2≤Cscale := by
    have hh : 0≤M*D/δ := by positivity
    dsimp only [Cscale]
    linarith only [hh]
  refine ⟨Cscale,k1,hCscale,hak,hk1,?_⟩
  intro b hb hbc hlog μ ε L hμ hμN hε hL ϑ χ W H J CJ Q S A B GQ GS hsys hW hH hHess hzero
    P R s hR hRhalf hRadius hs hballK hχball hcap hcapN U hlower
  have hRmul : R*Cscale≤μ := (le_div_iff₀ hCscale).mp hRadius
  have h2Rμ : 2*R≤μ := by
    have hh := mul_le_mul_of_nonneg_left hCs2 hR.le
    nlinarith only [hh,hRmul]
  have h2R1 : 2*R≤1 := by linarith only [hRhalf]
  have hSys := hSystem b hb hbc hlog μ ε L hμ hμN hε hL ϑ χ W H J CJ Q S A B GQ GS
    hsys hW hH hHess hzero P (2*R) s (by positivity) h2R1 h2Rμ hs hballK hχball hcap hcapN
  let σ : ℝ := (ε+(K0*μ)^2)^((p-2)/2)
  let C := nativeNormalSkewCoefficient A B (Fin.last m)
  let F := fun i : Fin (m+1) =>
    (s/μ) • nativeFullNormalLoad B H (nativeFluxOwnLoad Q) GQ GS (Fin.last m) i
  let Mf : ℝ := M*((μ+1)/μ)
  have hσ : 0<σ := Real.rpow_pos_of_pos (by positivity) _
  have hMf : 0≤Mf := by dsimp only [Mf];positivity
  have hP : joinTangentialNormal (P,0)∈HalfSpace.boundary (m+1) := by
    change (joinTangentialNormal (P,0)) (Fin.last m)=0
    exact joinTangentialNormal_last (P,0)
  have hupper : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x∈ball (joinTangentialNormal (P,0)) (2*R) → wkpBaseCoordinateCLM U x≤1 := by
    filter_upwards [hSys.2] with x hx he
    exact (le_abs_self _).trans (hx he).1
  have hEll : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x∈ball (joinTangentialNormal (P,0)) (2*R) →
      a<wkpBaseCoordinateCLM U x → ∀ ξ : Fin (m+1) → ℝ,
        (α*σ)*(∑ i,ξ i*ξ i)≤∑ i,∑ j,C i j x*ξ j*ξ i := by
    filter_upwards [hSys.2] with x hx he hv
    exact ((hx he).2 hv).1
  have hA (i j) : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x∈ball (joinTangentialNormal (P,0)) (2*R) →
      a<wkpBaseCoordinateCLM U x → ‖C i j x‖≤Λ*σ := by
    filter_upwards [hSys.2] with x hx he hv
    exact ((hx he).2 hv).2.1 i j
  have hF (j) : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x∈ball (joinTangentialNormal (P,0)) (2*R) →
      a<wkpBaseCoordinateCLM U x → ‖F j x‖≤Mf*σ := by
    filter_upwards [hSys.2] with x hx he hv
    exact ((hx he).2 hv).2.2 j
  have hμD : μ+1≤D := by
    dsimp only [D]
    linarith only [hμN,le_max_left N 0]
  have hMD : M*D≤δ*Cscale := by
    dsimp only [Cscale]
    have heq : δ*(2+M*D/δ)=2*δ+M*D := by field_simp <;> ring
    rw [heq]
    linarith only [hδ]
  have hForce : Mf*R≤δ := by
    have hc := (mul_le_mul_of_nonneg_left hMD hR.le).trans
      (by nlinarith only [mul_le_mul_of_nonneg_left hRmul hδ.le] :
        R*(δ*Cscale)≤δ*μ)
    have hsmall : M*(μ+1)*R≤δ*μ := by
      calc _ ≤ M*D*R :=
             mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hμD hM.le) hR.le
           _ ≤ _ := by nlinarith only [hc]
    dsimp only [Mf]
    have heq : M*((μ+1)/μ)*R=(M*(μ+1)*R)/μ := by ring
    rw [heq]
    exact (div_le_iff₀ hμ).mpr hsmall
  exact hLarge (joinTangentialNormal (P,0)) hP R hR C F U σ Mf hσ hMf
    hupper hEll hA hF hSys.1 hlower hForce

end WeightedCalderon.CriticalRegularity
