module
public import FirstLogNativeComponentActiveBandBounds
public import NativeSourceNormalSkewCoercivity
/-! First-log uniform native normal-strip coercivity. The genuine attained
positive component supplies an actual annulus. The reference correction is
literally skew, so the true full normal matrix has the same quadratic form.
Codex AI; attributed native skew and first-log tensor proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal Sobolev ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false

theorem exists_first_log_uniform_source_native_normal_strip_skew_coercivity {m : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1))) (EuclideanSpace ℝ (Fin (m+1))))
    (hE : ContDiff ℝ 2 (fun x => E x)) (hEi : ContDiff ℝ 2 (fun y => E.symm y))
    (K : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K) (hKt : K ⊆ E.target)
    (J0 J1 : ℝ) (hJ1 : 0≤J1)
    (p B0 a : ℝ) (hp : 1 < p) (ha : 0 < a) :
    ∃ α : ℝ,0 < α ∧
      ∀ (b : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hb : ContDiff ℝ ∞ b),
      HasCompactSupport b →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x∈K →
        |b (E.symm x)|≤J0 ∧ ‖gradient b (E.symm x)‖≤J1) →
      ∀ μ ε L : ℝ,0 < μ → μ ≤ B0 → 0 < ε → 1 ≤ L →
      ∀ (θ η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
        (W H : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)))
        (J : EuclideanSpace ℝ (Fin (m+1))×EuclideanSpace ℝ (Fin (m+1)) →
          EuclideanSpace ℝ (Fin (m+1)))
        (CJ : ℝ≥0) (Q S : Fin (m+1) → WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
        (A B : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
        (GQ GS : Fin (m+1) → Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1))),
      NativeFullNormalSystemOn E p ε L b K θ W H J CJ Q S A B GQ GS →
      ∀ l : Fin (m+1),∀ lo k : ℝ,a*μ ≤ lo →
      let D : Opens (EuclideanSpace ℝ (Fin (m+1))) :=
        ⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩
      let P := nativeH1GradientField D (W+H)
      let N := partialDerivCLM l (W+H);
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),η.toFun x ≠ 0 →
        x ∈ K ∧ ‖chartGradientMap E x (P.val (baseIndex (m+1) 1) x)‖ ≤ μ) →
      let σ : ℝ := (ε+μ^2)^((p-2)/2);
      ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),η.toFun x ≠ 0 →
        lo ≤ wkpBaseCoordinateCLM N x ∧ wkpBaseCoordinateCLM N x < k →
        ∀ ξ : Fin (m+1) → ℝ,(α*σ)*(∑ i,(ξ i)^2) ≤
          ∑ i,∑ j,nativeNormalSkewCoefficient A B l i j x*ξ j*ξ i := by
  obtain ⟨α,Λ,M,hα,_hΛ,_hM,hBand⟩ :=
    exists_first_log_uniform_native_component_active_band_bounds
      E hE hEi K hK hKt J0 J1 hJ1 p B0 (a/2) hp (by positivity)
  refine ⟨α,hα,?_⟩
  intro b hb hbc hlog μ ε L hμ hμB hε hL θ η W H J CJ Q S A B GQ GS hsys l lo k hlo
    D P N hupper σ
  let O : Set (EuclideanSpace ℝ (Fin (m+1))) := K ∩ {x | η.toFun x≠0}
  have hUpO : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x∈O →
      ‖chartGradientMap E x (P.val (baseIndex (m+1) 1) x)‖≤μ :=
    hupper.mono (fun x hx ho => (hx ho.2).2)
  have hbnd := hBand b hb hbc hlog μ ε L hμ hμB hε hL θ W H J CJ Q S A B GQ GS
    hsys l O inter_subset_left hUpO
  filter_upwards [hbnd,hupper,native_normal_skew_coefficient_quadratic_ae A B l]
    with x hx hu he
  intro hηx hstrip ξ
  have hactive : (a/2)*μ < wkpBaseCoordinateCLM N x := by
    have hhalf : (a/2)*μ < a*μ := by nlinarith only [mul_pos ha hμ]
    exact hhalf.trans_le (hlo.trans hstrip.1)
  have hh := (hx ⟨(hu hηx).1,hηx⟩ hactive).1 ξ
  rw [he ξ]
  simpa only [σ,sq] using hh

end WeightedCalderon.CriticalRegularity
