module

public import CompactTestFamilyIntegral
public import CompactParameterSmooth

/-! A genuine native distribution commutes with TWO actual compact parameter integrals of a smooth common-support family. All fixed-support tests, the inner smooth family and both interchanges are constructed from the actual LF finite-order Banach-jet theorem. No distributional Fubini or normed-LF premise is assumed. Codex AI generalizes its checked iterated factor-family construction and retains Mathlib/PDEAtlas compact calculus attribution. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
variable {n m : ℕ}
local notation "A" => EuclideanSpace ℝ (Fin n)
local notation "B" => EuclideanSpace ℝ (Fin m)

theorem native_distribution_iterated_compact_integral
    (Ω : Opens X) (T : 𝓓'(Ω,ℝ)) (K : Compacts X) (hK : (K : Set X) ⊆ (Ω : Set X))
    (H : (A × B) × X → ℝ) (hH : ContDiff ℝ ∞ H)
    (hSupport : ∀ p z, z ∉ (K : Set X) → H (p,z) = 0)
    (L : Set A) (hL : IsCompact L) (M : Set B) (hM : IsCompact M) :
    ∃ Ψ : 𝓓(Ω,ℝ),
      (∀ z, Ψ z = ∫ s in L, ∫ t in M, H ((s,t),z)) ∧
      T Ψ = ∫ s in L, ∫ t in M,
        T (TestFunction.ofSupportedIn hK (compactTestFamily K H hH hSupport (s,t))) := by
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
    simp only [hSupport (s,_) z hz,integral_zero]
  have hInner (s : A) :
      T (TestFunction.ofSupportedIn hK (compactTestFamily K J hJ hJS s)) =
        ∫ t in M, T (TestFunction.ofSupportedIn hK (compactTestFamily K H hH hSupport (s,t))) := by
    let Hs : B × X → ℝ := fun z => H ((s,z.1),z.2)
    have hHs : ContDiff ℝ ∞ Hs :=
      hH.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)
    have hSs : ∀ t z, z ∉ (K : Set X) → Hs (t,z) = 0 :=
      fun t z hz => hSupport (s,t) z hz
    have he : TestFunction.ofSupportedIn hK (compactTestFamily K J hJ hJS s) =
        TestFunction.ofSupportedIn hK (compactTestIntegral K Hs hHs hSs M hM) := by
      ext z
      rfl
    rw [he,(distribution_compact_family_integral Ω T K hK Hs hHs hSs M hM).2]
    apply setIntegral_congr_fun hM.measurableSet
    intro t _
    have ht : TestFunction.ofSupportedIn hK (compactTestFamily K Hs hHs hSs t) =
        TestFunction.ofSupportedIn hK (compactTestFamily K H hH hSupport (s,t)) := by
      ext z
      rfl
    exact congrArg T ht
  let Ψ : 𝓓(Ω,ℝ) := TestFunction.ofSupportedIn hK (compactTestIntegral K J hJ hJS L hL)
  refine ⟨Ψ,(fun z => rfl),?_⟩
  change T (TestFunction.ofSupportedIn hK (compactTestIntegral K J hJ hJS L hL)) = _
  rw [(distribution_compact_family_integral Ω T K hK J hJ hJS L hL).2]
  simp_rw [hInner]

end WeightedCalderon.DistributionRegularity
end
