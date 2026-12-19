module

public import NativeMetricGreenDifferenceSmooth
public import NativeMetricSourceOffDiagonalPairing

/-! The actual metric cutoff commutator is a linear functional of the true
value/gradient/second jet (with zero second-order coefficients). Its canonical
source pairing is derived from the genuine native source jet theorem on the
ORIGINAL fixed source space and ACTUAL support separation. This is an
intermediate exact identity, not a supplied commutator or Fubini certificate.
Codex AI; native source pairing by Codex AI and
root's actual-support jet integration, with retained attribution, are reused. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace CalderonN
open WeightedCalderon.GreenSource
open scoped ENNReal ContDiff Distributions Topology Matrix.Norms.Elementwise
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

def nativeMetricGreenDifferenceErrorJet (a : E → Mat n) (χ : E → ℝ) (q : E) :
    CalderonPatch.ScalarSecondJet n →ₗ[ℝ] ℝ where
  toFun v := v.1 * negativeBallDivergence a χ q -
    2 * ∑ i, ∑ j, a q i j * coordDeriv i χ q * v.2.1 j
  map_add' v w := by
    change (v.1+w.1)*negativeBallDivergence a χ q -
      2*(∑ i,∑ j,a q i j*coordDeriv i χ q*(v.2.1 j+w.2.1 j)) = _
    simp only [mul_add,Finset.sum_add_distrib]
    ring
  map_smul' c v := by
    change (c*v.1)*negativeBallDivergence a χ q -
      2*(∑ i,∑ j,a q i j*coordDeriv i χ q*(c*v.2.1 j)) =
      c*(v.1*negativeBallDivergence a χ q -
        2*(∑ i,∑ j,a q i j*coordDeriv i χ q*v.2.1 j))
    have he : (∑ i,∑ j,a q i j*coordDeriv i χ q*(c*v.2.1 j)) =
        c*(∑ i,∑ j,a q i j*coordDeriv i χ q*v.2.1 j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [he]
    ring

theorem nativeMetricGreenDifferenceErrorJet_smoothSecondJet
    [NeZero n] (a : E → Mat n) (χ : E → ℝ)
    {U : Set E} (hU : IsOpen U) {q : E} (hq : q ∈ U)
    (u : E → ℝ) (hu : ContDiffOn ℝ ∞ u U) :
    nativeMetricGreenDifferenceErrorJet a χ q (CalderonPatch.smoothSecondJet hU hq u hu) =
      greenSourceCutoffError a χ u q := rfl

theorem nativeMetricGreenDifferenceErrorJet_offDiagonal
    [NeZero n] {S : Set E} (hS : IsOpen S)
    {g : MetricField n} (hg : SmoothMetric S g)
    {G : E × E → ℝ} (hG : OffDiagonalHarmonicKernel S g G)
    (q : E) (hq : q ∈ S) (a : E → Mat n) (χ : E → ℝ)
    (y : E) (hy : y ∈ S \ {q}) :
    offDiagonalParameterJet hS hg hG q hq (nativeMetricGreenDifferenceErrorJet a χ q) y =
      greenSourceCutoffError a χ (fun x => G (y,x)) q := by
  dsimp only [offDiagonalParameterJet]
  rw [dite_eq_left hy]
  rfl

theorem nativeMetricGreenDifference_canonical_commutator_pairing
    {m : ℕ}
    (S : Opens (EuclideanSpace ℝ (Fin (m+1)))) (g : MetricField (m+1))
    (hg : SmoothMetric (S : Set (EuclideanSpace ℝ (Fin (m+1)))) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hT : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      T (nativeFirstVariableMetricNegativeTestCLM (Nat.succ_pos m) S S g hg Ψ) =
        ∫ x,Ψ (x,x)*chartVolume g x ∂volume.restrict (S : Set (EuclideanSpace ℝ (Fin (m+1)))))
    (hSym : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),T Ψ = T (nativeProductTestSwap S S Ψ))
    (G : (EuclideanSpace ℝ (Fin (m+1))) × (EuclideanSpace ℝ (Fin (m+1))) → ℝ)
    (hG : ContDiffOn ℝ ∞ G (OffDiagonal (S : Set (EuclideanSpace ℝ (Fin (m+1))))))
    (hToff : T.comp (TestFunction.monoCLM ℝ :
        𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ)) =
      Distribution.ofFun (nativeOffDiagonalDomain S)
        (fun z => chartVolume g z.1*G z*chartVolume g z.2)
        (volume.restrict (nativeOffDiagonalDomain S : Set
          ((EuclideanSpace ℝ (Fin (m+1))) × (EuclideanSpace ℝ (Fin (m+1)))))) ⊤)
    (H : Compacts (EuclideanSpace ℝ (Fin (m+1))))
    (hHS : (H : Set (EuclideanSpace ℝ (Fin (m+1)))) ⊆ (S : Set (EuclideanSpace ℝ (Fin (m+1)))))
    (q : EuclideanSpace ℝ (Fin (m+1))) (hq : q ∈ (S : Set (EuclideanSpace ℝ (Fin (m+1)))))
    (f : 𝓓_{H}(EuclideanSpace ℝ (Fin (m+1)),ℝ)) (hqf : q ∉ tsupport (f : _ → ℝ))
    (a : EuclideanSpace ℝ (Fin (m+1)) → Mat (m+1))
    (χ : EuclideanSpace ℝ (Fin (m+1)) → ℝ) :
    Integrable (fun y => (chartVolume g y*f y) *
      greenSourceCutoffError a χ (fun x => G (y,x)) q) ∧
      greenSourceCutoffError a χ
        (nativeMetricGreenSourcePotential (Nat.succ_pos m) S g hg T hT
          (TestFunction.ofSupportedIn hHS f)) q =
        ∫ y,(chartVolume g y*f y)*greenSourceCutoffError a χ (fun x => G (y,x)) q := by
  let hHK := native_metric_green_offDiagonal_harmonic_kernel
    (Nat.succ_pos m) S g hg T hT hSym G hG hToff
  let D := nativeMetricGreenDifferenceErrorJet a χ q
  obtain ⟨hI,hEq⟩ := native_metric_source_secondJet_integral_off_support
    S g hg T hT hSym G hG hToff H hHS q hq f hqf D
  have he : (fun y => (chartVolume g y*f y)*offDiagonalParameterJet S.isOpen hg hHK q hq D y) =
      (fun y => (chartVolume g y*f y)*greenSourceCutoffError a χ (fun x => G (y,x)) q) := by
    funext y
    by_cases hyf : y ∈ tsupport (f : _ → ℝ)
    · have hyS := hHS (f.tsupport_subset hyf)
      have hyq : y ≠ q := fun he => hqf (he ▸ hyf)
      rw [nativeMetricGreenDifferenceErrorJet_offDiagonal S.isOpen hg hHK q hq a χ y
        ⟨hyS,fun hy => hyq (mem_singleton_iff.mp hy)⟩]
    · rw [image_eq_zero_of_notMem_tsupport hyf,mul_zero,zero_mul,zero_mul]
  change Integrable (fun y => (chartVolume g y*f y)*offDiagonalParameterJet S.isOpen hg hHK q hq D y) at hI
  rw [he] at hI
  change D (CalderonPatch.smoothSecondJet S.isOpen hq
    (nativeMetricGreenSourcePotential (Nat.succ_pos m) S g hg T hT (TestFunction.ofSupportedIn hHS f))
    (nativeMetricGreenSourcePotential_smooth (Nat.succ_pos m) S g hg T hT _)) =
      ∫ y,(chartVolume g y*f y)*offDiagonalParameterJet S.isOpen hg hHK q hq D y at hEq
  rw [he] at hEq
  exact ⟨hI,hEq⟩

end WeightedCalderon.DistributionRegularity
end
