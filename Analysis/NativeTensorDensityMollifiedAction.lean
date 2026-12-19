module

public import NativeTensorDensityRegularization
public import NativeTensorDensityIteratedAction
public import NativeTensorDensityChangeVariables

/-! A true tensor-annihilating native distribution has ZERO double mollified translated-cutoff action. Both sides are actual native compact tests constructed by iterated integration. Their equality is proved by the true source-support removal and Haar subtraction changes of variables. All tensor factorization and LF/integral interchanges have already been derived; no density, convergence, interchange or desired action identity is input. Codex AI, with its checked compact/native foundations and pinned Mathlib measure calculus attributed. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
variable {n m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "F" => EuclideanSpace ℝ (Fin m)
local notation "X" => E × F

theorem native_tensor_annihilator_double_translated_action_zero
    (S : Opens E) (U : Opens F) (T : 𝓓'(nativeProductDomain S U,ℝ))
    (hT : ∀ φ : 𝓓(S,ℝ), ∀ f : 𝓓(U,ℝ), T (nativeTensorTest S U φ f) = 0)
    (χ : 𝓓(S,ℝ)) (ξ : 𝓓(U,ℝ)) (Ψ : 𝓓(nativeProductDomain S U,ℝ))
    (ρ : E → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ)
    (σ : F → ℝ) (hσ : ContDiff ℝ ∞ σ) (hσc : HasCompactSupport σ) :
    (∫ s : E, ∫ t : F, ρ s*σ t*
      T (nativeTensorTranslatedCutoffTest S U χ ξ Ψ (-(s,t)))) = 0 := by
  let θ := nativeTensorTest S U χ ξ
  let K : Compacts X := ⟨tsupport (θ : X → ℝ),θ.hasCompactSupport⟩
  have hK : (K : Set X) ⊆ (nativeProductDomain S U : Set X) := θ.tsupport_subset
  let H : (E × F) × X → ℝ := fun z =>
    ρ z.1.1*σ z.1.2*(θ z.2*Ψ (z.2-z.1))
  have hH : ContDiff ℝ ∞ H :=
    ((hρ.comp contDiff_fst.fst).mul (hσ.comp contDiff_fst.snd)).mul
      ((θ.contDiff.comp contDiff_snd).mul (Ψ.contDiff.comp (contDiff_snd.sub contDiff_fst)))
  have hSupport : ∀ p z, z ∉ (K : Set X) → H (p,z) = 0 := by
    intro p z hz
    change ρ p.1*σ p.2*(θ z*Ψ (z-p)) = 0
    rw [image_eq_zero_of_notMem_tsupport hz,zero_mul,mul_zero]
  obtain ⟨ΦA,hΦA,hTA⟩ := native_distribution_iterated_compact_integral
    (nativeProductDomain S U) T K hK H hH hSupport
    (tsupport ρ) hρc (tsupport σ) hσc
  have hTest (s : E) (t : F) :
      TestFunction.ofSupportedIn hK (compactTestFamily K H hH hSupport (s,t)) =
        (ρ s*σ t) • nativeTensorTranslatedCutoffTest S U χ ξ Ψ (-(s,t)) := by
    ext z
    change ρ s*σ t*(θ z*Ψ (z-(s,t))) =
      (ρ s*σ t)*(θ z*Ψ (z+(-(s,t))))
    rw [sub_eq_add_neg]
  have hTTest (s : E) (t : F) :
      T (TestFunction.ofSupportedIn hK (compactTestFamily K H hH hSupport (s,t))) =
        ρ s*σ t*T (nativeTensorTranslatedCutoffTest S U χ ξ Ψ (-(s,t))) := by
    rw [hTest,map_smul]
    rfl
  have hTAfull : T ΦA = ∫ s : E, ∫ t : F, ρ s*σ t*
      T (nativeTensorTranslatedCutoffTest S U χ ξ Ψ (-(s,t))) := by
    rw [hTA]
    simp_rw [hTTest]
    exact native_tensor_weighted_remove_support_domains
      (fun p : X => T (nativeTensorTranslatedCutoffTest S U χ ξ Ψ (-p))) ρ σ
  let L : Set E := Prod.fst '' tsupport (Ψ : X → ℝ)
  let M : Set F := Prod.snd '' tsupport (Ψ : X → ℝ)
  have hL : IsCompact L := Ψ.hasCompactSupport.image continuous_fst
  have hM : IsCompact M := Ψ.hasCompactSupport.image continuous_snd
  have hSupp : tsupport (Ψ : X → ℝ) ⊆ L ×ˢ M :=
    fun z hz => ⟨⟨z,hz,rfl⟩,⟨z,hz,rfl⟩⟩
  obtain ⟨ΦB,hΦB,hTB⟩ := native_tensor_annihilator_separable_regularization
    S U T hT χ ξ Ψ ρ hρ σ hσ L hL M hM
  have hBA : ΦB = ΦA := by
    ext z
    rw [hΦB z,hΦA z]
    calc
      _ = ∫ s in L, ∫ t in M,
          Ψ (s,t)*(χ z.1*ξ z.2)*ρ (z.1-s)*σ (z.2-t) := by
        apply setIntegral_congr_fun hL.measurableSet
        intro s _
        apply setIntegral_congr_fun hM.measurableSet
        intro t _
        ring
      _ = ∫ s : E, ∫ t : F,
          Ψ (s,t)*(χ z.1*ξ z.2)*ρ (z.1-s)*σ (z.2-t) :=
        native_tensor_regularization_remove_support_domains
          Ψ ρ σ (χ z.1*ξ z.2) z.1 z.2 L M hSupp
      _ = ∫ s : E, ∫ t : F,
          ρ s*σ t*((χ z.1*ξ z.2)*Ψ (z.1-s,z.2-t)) :=
        native_tensor_regularization_change_variables Ψ ρ σ (χ z.1*ξ z.2) z.1 z.2
      _ = ∫ s in tsupport ρ, ∫ t in tsupport σ,
          ρ s*σ t*((χ z.1*ξ z.2)*Ψ (z.1-s,z.2-t)) :=
        (native_tensor_weighted_remove_support_domains
          (fun p : X => (χ z.1*ξ z.2)*Ψ (z.1-p.1,z.2-p.2)) ρ σ).symm
      _ = ∫ s in tsupport ρ, ∫ t in tsupport σ, H ((s,t),z) := by
        apply setIntegral_congr_fun hρc.measurableSet
        intro s _
        apply setIntegral_congr_fun hσc.measurableSet
        intro t _
        rfl
  have hTAzero : T ΦA = 0 := by
    rw [← hBA]
    exact hTB
  exact hTAfull.symm.trans hTAzero

end WeightedCalderon.DistributionRegularity
end
