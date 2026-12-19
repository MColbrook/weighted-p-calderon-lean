module

public import NativeTensorDensityIntegral
public import CompactParameterSmooth

/-! Actual iterated compact integrals of smooth pure-tensor test families are annihilated by a native tensor-annihilating distribution. Both integrations are genuine supported test integrals; the inner smooth family and both LF/Bochner interchanges are PROVED from compactness and true finite-order continuity. No density/extensionality or interchange premise is assumed. Codex AI; its compact-integral foundation and pinned Mathlib parameter calculus are reused with attribution. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
variable {n m : ℕ}
local notation "A" => EuclideanSpace ℝ (Fin n)
local notation "B" => EuclideanSpace ℝ (Fin m)
local notation "X" => E × F

theorem native_tensor_annihilator_iterated_compact_integral
    (S : Opens E) (U : Opens F) (T : 𝓓'(nativeProductDomain S U,ℝ))
    (hT : ∀ φ : 𝓓(S,ℝ), ∀ f : 𝓓(U,ℝ), T (nativeTensorTest S U φ f) = 0)
    (K : Compacts X) (hK : (K : Set X) ⊆ (nativeProductDomain S U : Set X))
    (H : (A × B) × X → ℝ) (hH : ContDiff ℝ ∞ H)
    (hSupport : ∀ s t z, z ∉ (K : Set X) → H ((s,t),z) = 0)
    (φ : A → B → 𝓓(S,ℝ)) (f : A → B → 𝓓(U,ℝ))
    (hFactor : ∀ s t z, H ((s,t),z) = φ s t z.1 * f s t z.2)
    (L : Set A) (hL : IsCompact L) (M : Set B) (hM : IsCompact M) :
    ∃ Ψ : 𝓓(nativeProductDomain S U,ℝ),
      (∀ z, Ψ z = ∫ s in L, ∫ t in M, H ((s,t),z)) ∧ T Ψ = 0 := by
  let J : A × X → ℝ := fun z => ∫ t in M, H ((z.1,t),z.2)
  have hPerm : ContDiff ℝ ∞
      (fun z : (A × X) × B => ((z.1.1,z.2),z.1.2)) :=
    (contDiff_fst.fst.prodMk contDiff_snd).prodMk contDiff_fst.snd
  have hJ : ContDiff ℝ ∞ J :=
    WeightedCalderon.Parametric.contDiff_compactIntegral
      (fun z : (A × X) × B => H ((z.1.1,z.2),z.1.2)) (hH.comp hPerm) M hM
  have hJS : ∀ s z, z ∉ (K : Set X) → J (s,z) = 0 := by
    intro s z hz
    change (∫ t in M, H ((s,t),z)) = 0
    simp only [hSupport s _ z hz,integral_zero]
  have hZero (s : A) :
      T (TestFunction.ofSupportedIn hK (compactTestFamily K J hJ hJS s)) = 0 := by
    let Hs : B × X → ℝ := fun z => H ((s,z.1),z.2)
    have hHs : ContDiff ℝ ∞ Hs :=
      hH.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)
    have hSs : ∀ t z, z ∉ (K : Set X) → Hs (t,z) = 0 :=
      fun t z hz => hSupport s t z hz
    have hi := native_tensor_annihilator_compact_family_integral
      S U T hT K hK Hs hHs hSs (φ s) (f s) (fun t z => hFactor s t z) M hM
    have he : TestFunction.ofSupportedIn hK (compactTestFamily K J hJ hJS s) =
        TestFunction.ofSupportedIn hK (compactTestIntegral K Hs hHs hSs M hM) := by
      ext z
      rfl
    exact (congrArg T he).trans hi
  let Ψ : 𝓓(nativeProductDomain S U,ℝ) :=
    TestFunction.ofSupportedIn hK (compactTestIntegral K J hJ hJS L hL)
  refine ⟨Ψ,(fun z => rfl),?_⟩
  change T (TestFunction.ofSupportedIn hK (compactTestIntegral K J hJ hJS L hL)) = 0
  rw [(distribution_compact_family_integral (nativeProductDomain S U) T K hK J hJ hJS L hL).2]
  simp only [hZero,integral_zero]

end WeightedCalderon.DistributionRegularity
end
