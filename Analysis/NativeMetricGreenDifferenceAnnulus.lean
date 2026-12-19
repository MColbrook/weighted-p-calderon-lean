module

public import NativeMetricGreenDifferenceCutoff
public import NativeMetricGreenOffDiagonalPotential
public import Proof.CalderonN.EllipticCalculus

/-! A true annular integral correction for the canonical native source potential.
The compact residual is proved to avoid the plateau, so the literal Green
integral is genuinely integrable. The smaller-domain function need only be
smooth there and satisfy its actual PDE. These are explicit intermediate
inputs, to be supplied by the actual second native source family downstream.
No across-pole column L1 or source-inverse certificate is used.
AI author: Codex AI, adapting the attributed compact-integrability argument
of Codex AI's NativeMetricGreenAnnularTest. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace CalderonN
open scoped ENNReal ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem nativeMetricGreenDifference_annular_source_correction
    (hn : 0 < n) (S : Opens E) (g : MetricField n)
    (hg : SmoothMetric (S : Set E) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (hT : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      T (nativeFirstVariableMetricNegativeTestCLM hn S S g hg Ψ) =
        ∫ x, Ψ (x,x)*chartVolume g x ∂volume.restrict (S : Set E))
    (hSym : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      T Ψ = T (nativeProductTestSwap S S Ψ))
    (G : E × E → ℝ) (hG : ContDiffOn ℝ ∞ G (OffDiagonal (S : Set E)))
    (hToff : T.comp (TestFunction.monoCLM ℝ :
        𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ)) =
      Distribution.ofFun (nativeOffDiagonalDomain S)
        (fun z : E × E => chartVolume g z.1*G z*chartVolume g z.2)
        (volume.restrict (nativeOffDiagonalDomain S : Set (E × E))) ⊤)
    (B : Opens E) (hBS : B ≤ S) (u : E → ℝ)
    (hu : ContDiffOn ℝ ∞ u (B : Set E)) (χ f : 𝓓(B,ℝ))
    {U : Set E} (hU : IsOpen U) (hUB : U ⊆ (B : Set E))
    (hχ : EqOn (fun x => χ x) (fun _ => 1) U)
    (hPDE : EqOn (fun x => -laplace g u x) (fun x => f x) (B : Set E))
    (q : E) (hq : q ∈ U) :
    let R := nativeMetricGreenDifferenceResidual hn S g hg B hBS u hu χ f
    Integrable (fun z => G (q,z)*R z*chartVolume g z) ∧
      nativeMetricGreenSourcePotential hn S g hg T hT (enlargeNativeTest hBS f) q-u q =
        -(∫ z,G (q,z)*R z*chartVolume g z) := by
  dsimp only
  let R := nativeMetricGreenDifferenceResidual hn S g hg B hBS u hu χ f
  have hqS : q ∈ (S : Set E) := hBS (hUB hq)
  have havoid := nativeMetricGreenDifferenceResidual_tsupport_avoids_plateau
    hn S g hg B hBS u hu χ f hU hUB hχ hPDE
  have hqR : q ∉ tsupport (R : E → ℝ) := fun h => (havoid h) hq
  let O : Set E := (S : Set E) \ {q}
  have hO : IsOpen O := S.isOpen.sdiff isClosed_singleton
  have hRO : tsupport (R : E → ℝ) ⊆ O := by
    intro x hx
    refine ⟨R.tsupport_subset hx,?_⟩
    exact fun he => hqR ((mem_singleton_iff.mp he) ▸ hx)
  have hrow : ContDiffOn ℝ ∞ (fun x => G (q,x)*chartVolume g x) O :=
    (hG.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x hx => ⟨hqS,hx.1,fun he => hx.2 (mem_singleton_iff.mpr he.symm)⟩)).mul
      ((contDiffOn_metric_volume hg).mono sdiff_subset)
  have hglob : ContDiff ℝ ∞ (fun x => R x*(G (q,x)*chartVolume g x)) :=
    CalderonN.Elliptic.contDiff_mul_of_tsupport_subset hO R.contDiff hRO hrow
  have hcompact : HasCompactSupport (fun x => R x*(G (q,x)*chartVolume g x)) :=
    R.hasCompactSupport.mono (fun x hx hz => hx (by
      change R x*(G (q,x)*chartVolume g x) = 0
      rw [hz,zero_mul]))
  have hI : Integrable (fun z => G (q,z)*R z*chartVolume g z) := by
    apply (hglob.continuous.integrable_of_hasCompactSupport hcompact).congr
    filter_upwards with z
    change R z*(G (q,z)*chartVolume g z) = G (q,z)*R z*chartVolume g z
    ring
  have hrep := native_metric_kernel_source_integral_off_support S g hg T G hG hToff
    R (nativeMetricGreenSourcePotential hn S g hg T hT R)
    (nativeMetricGreenSourcePotential_smooth hn S g hg T hT R)
    (nativeMetricGreenSourcePotential_reading hn S g hg T hT R)
  have hp : nativeMetricGreenSourcePotential hn S g hg T hT R q =
      ∫ z,G (q,z)*R z*chartVolume g z := hrep ⟨hqS,hqR⟩
  have hc := nativeMetricGreenDifference_source_correction hn S g hg T hT hSym
    B hBS u hu χ f q hqS
  have hχq : χ q = 1 := hχ hq
  rw [hχq,one_mul] at hc
  change nativeMetricGreenSourcePotential hn S g hg T hT (enlargeNativeTest hBS f) q-u q =
    -nativeMetricGreenSourcePotential hn S g hg T hT R q at hc
  rw [hp] at hc
  exact ⟨hI,hc⟩

end WeightedCalderon.DistributionRegularity
end
