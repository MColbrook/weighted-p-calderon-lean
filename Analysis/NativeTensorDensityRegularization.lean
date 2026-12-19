module

public import NativeTensorDensityIteratedIntegral
public import NativeTensorDensityTranslation

/-! Concrete smooth separable regularizations of every native product test are annihilated by a pure-tensor-annihilating native distribution. The actual factor tests, fixed compact product support and BOTH integral interchanges are constructed. Smooth kernels rho/sigma are ordinary functions, later specialized to genuine normalized bumps; no tensor-density or desired test-action certificate is assumed. Codex AI; native compact test calculus and the derived LF finite-order compact integrals are reused with attribution. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

def nativeTensorCutoffTranslateTest
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Opens E) (χ : 𝓓(S,ℝ)) (ρ : E → ℝ) (hρ : ContDiff ℝ ∞ ρ) (s : E) : 𝓓(S,ℝ) :=
  ⟨fun x => χ x*ρ (x-s), χ.contDiff.mul (hρ.comp (contDiff_id.sub contDiff_const)),
    χ.hasCompactSupport.mul_right,tsupport_mul_subset_left.trans χ.tsupport_subset⟩

theorem native_tensor_annihilator_separable_regularization
    {n m : ℕ}
    (S : Opens (EuclideanSpace ℝ (Fin n))) (U : Opens (EuclideanSpace ℝ (Fin m)))
    (T : 𝓓'(nativeProductDomain S U,ℝ))
    (hT : ∀ φ : 𝓓(S,ℝ), ∀ f : 𝓓(U,ℝ), T (nativeTensorTest S U φ f) = 0)
    (χ : 𝓓(S,ℝ)) (ξ : 𝓓(U,ℝ)) (Ψ : 𝓓(nativeProductDomain S U,ℝ))
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    (σ : EuclideanSpace ℝ (Fin m) → ℝ) (hσ : ContDiff ℝ ∞ σ)
    (L : Set (EuclideanSpace ℝ (Fin n))) (hL : IsCompact L)
    (M : Set (EuclideanSpace ℝ (Fin m))) (hM : IsCompact M) :
    ∃ Φ : 𝓓(nativeProductDomain S U,ℝ),
      (∀ z, Φ z = ∫ s in L, ∫ t in M,
        Ψ (s,t)*χ z.1*ξ z.2*ρ (z.1-s)*σ (z.2-t)) ∧ T Φ = 0 := by
  let K : Compacts (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
    ⟨tsupport (χ : EuclideanSpace ℝ (Fin n) → ℝ) ×ˢ
      tsupport (ξ : EuclideanSpace ℝ (Fin m) → ℝ),χ.hasCompactSupport.prod ξ.hasCompactSupport⟩
  have hK : (K : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) ⊆ (nativeProductDomain S U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :=
    fun z hz => ⟨χ.tsupport_subset hz.1,ξ.tsupport_subset hz.2⟩
  let H : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → ℝ :=
    fun z => Ψ z.1*χ z.2.1*ξ z.2.2*ρ (z.2.1-z.1.1)*σ (z.2.2-z.1.2)
  have hH : ContDiff ℝ ∞ H :=
    ((((Ψ.contDiff.comp contDiff_fst).mul (χ.contDiff.comp contDiff_snd.fst)).mul
      (ξ.contDiff.comp contDiff_snd.snd)).mul
      (hρ.comp (contDiff_snd.fst.sub contDiff_fst.fst))).mul
      (hσ.comp (contDiff_snd.snd.sub contDiff_fst.snd))
  have hSupport : ∀ s t z, z ∉ (K : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) → H ((s,t),z) = 0 := by
    intro s t z hz
    by_cases hx : z.1 ∈ tsupport (χ : EuclideanSpace ℝ (Fin n) → ℝ)
    · have hy : z.2 ∉ tsupport (ξ : EuclideanSpace ℝ (Fin m) → ℝ) :=
        fun hy => hz ⟨hx,hy⟩
      simp only [H,image_eq_zero_of_notMem_tsupport hy,mul_zero,zero_mul]
    · simp only [H,image_eq_zero_of_notMem_tsupport hx,mul_zero,zero_mul]
  have hFactor : ∀ s t z, H ((s,t),z) =
      (Ψ (s,t) • nativeTensorCutoffTranslateTest S χ ρ hρ s) z.1 *
        nativeTensorCutoffTranslateTest U ξ σ hσ t z.2 := by
    intro s t z
    change Ψ (s,t)*χ z.1*ξ z.2*ρ (z.1-s)*σ (z.2-t) =
      (Ψ (s,t)*(χ z.1*ρ (z.1-s)))*(ξ z.2*σ (z.2-t))
    ring
  obtain ⟨Φ,hΦ,hzero⟩ := native_tensor_annihilator_iterated_compact_integral
    S U T hT K hK H hH hSupport
    (fun s t => Ψ (s,t) • nativeTensorCutoffTranslateTest S χ ρ hρ s)
    (fun _ t => nativeTensorCutoffTranslateTest U ξ σ hσ t) hFactor L hL M hM
  exact ⟨Φ,hΦ,hzero⟩

end WeightedCalderon.DistributionRegularity
end
