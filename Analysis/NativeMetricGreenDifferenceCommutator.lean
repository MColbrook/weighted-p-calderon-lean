module

public import NativeMetricGreenDifferenceJet
public import Proof.CalderonN.CompactSmoothExtension

/-! Exact metric-density identity for the ACTUAL native compact residual.
A genuine global smooth extension is constructed near the compact cutoff
support; all outside values remain arbitrary. The local source equation and
the true cutoff plateau discharge the extra forcing term. No desired
commutator identity, global source smoothness or inverse certificate is input.
Codex AI; pinned BSD-3-Clause metric product calculus reused. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace Filter CalderonN
open scoped ENNReal ContDiff Distributions Topology Matrix.Norms.Elementwise
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem nativeMetricGreenDifferenceResidual_density_commutator
    (hn : 0 < n) (S : Opens E) (g : MetricField n)
    (hg : SmoothMetric (S : Set E) g)
    (B : Opens E) (hBS : B ≤ S) (u : E → ℝ)
    (hu : ContDiffOn ℝ ∞ u (B : Set E)) (χ f : 𝓓(B,ℝ))
    (hχf : EqOn (fun x => χ x) (fun _ => 1) (Function.support (f : E → ℝ)))
    (hPDE : EqOn (fun x => -laplace g u x) (fun x => f x) (B : Set E))
    (a : E → Mat n) (ha : ContDiff ℝ ∞ a)
    (haG : EqOn a (fun z => (fun i j => divergenceCoeff g z i j : Mat n)) (B : Set E))
    (x : E) :
    chartVolume g x * nativeMetricGreenDifferenceResidual hn S g hg B hBS u hu χ f x =
      greenSourceCutoffError a χ u x := by
  let φ := nativeMetricGreenDifferenceCutoff S B hBS u hu χ
  have hφsupp : tsupport (φ : E → ℝ) ⊆ tsupport (χ : E → ℝ) := by
    apply closure_mono
    intro z hz
    change χ z ≠ 0
    intro hzero
    apply hz
    change χ z*u z = 0
    rw [hzero,zero_mul]
  have hCF (z : E) : χ z*f z = f z := by
    by_cases hz : f z = 0
    · rw [hz,mul_zero]
    · have h1 : χ z = 1 := hχf hz
      rw [h1,one_mul]
  change chartVolume g x * (nativeMetricNegativeTestCLM hn S g hg φ x-f x) = _
  rw [nativeMetricNegativeTestCLM_apply]
  by_cases hx : x ∈ tsupport (χ : E → ℝ)
  · have hxB := χ.tsupport_subset hx
    have hxS := hBS hxB
    obtain ⟨b,hb,_,V,hV,hKV,hVB,hbEq⟩ :=
      exists_contDiff_extension_near_compact B.isOpen χ.hasCompactSupport χ.tsupport_subset hu
    have hφb : (φ : E → ℝ) = fun z => χ z*b z := by
      funext z
      change χ z*u z = χ z*b z
      by_cases hz : z ∈ tsupport (χ : E → ℝ)
      · rw [hbEq (hKV hz)]
      · rw [image_eq_zero_of_notMem_tsupport hz,zero_mul,zero_mul]
    have hcoef : a =ᶠ[nhds x] fun z => (fun i j => divergenceCoeff g z i j : Mat n) := by
      filter_upwards [B.isOpen.mem_nhds hxB] with z hz
      exact haG hz
    have hnear : b =ᶠ[nhds x] u := by
      filter_upwards [hV.mem_nhds (hKV hx)] with z hz
      exact hbEq hz
    have hnegφ := negativeBallDivergence_eq_neg_laplace_density
      S.isOpen hg (χ.contDiff.mul hb) hxS hcoef
    have hnegbase : negativeBallDivergence a b x = f x*chartVolume g x := by
      rw [negativeBallDivergence_eq_neg_laplace_density S.isOpen hg hb hxS hcoef,
        laplace_congrOn hV (g := g) (h := g) (fun _ _ => rfl) hbEq (hKV hx)]
      have hp : -laplace g u x = f x := hPDE hxB
      rw [hp]
    have hD (j : Fin n) : coordDeriv j b x = coordDeriv j u x :=
      congrArg (fun L : E →L[ℝ] ℝ => L (axis j)) hnear.fderiv_eq
    have hErr : greenSourceCutoffError a χ b x = greenSourceCutoffError a χ u x := by
      simp only [greenSourceCutoffError,hnear.eq_of_nhds,hD]
    have hs (i j : Fin n) : a x i j = a x j i := by
      rw [haG hxB]
      exact divergenceCoeff_symm hg hxS i j
    have hprod := negativeBallDivergence_mul_eq_at_symm ha χ.contDiff hb x hs
    rw [hnegbase,hErr] at hprod
    rw [hφb]
    calc
      _ = (-laplace g (fun z => χ z*b z) x*chartVolume g x)-f x*chartVolume g x := by ring
      _ = (χ x*f x-f x)*chartVolume g x+greenSourceCutoffError a χ u x := by
        rw [← hnegφ,hprod]
        ring
      _ = _ := by rw [hCF,sub_self,zero_mul,zero_add]
  · have hχ0 : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
    have hf0 : f x = 0 := by
      by_contra hf
      have h1 : χ x = 1 := hχf hf
      exact zero_ne_one (hχ0.symm.trans h1)
    have hLap : laplace g (φ : E → ℝ) x = 0 :=
      image_eq_zero_of_notMem_tsupport
        (fun h => hx (hφsupp (tsupport_laplace_subset g (φ : E → ℝ) h)))
    have hnear : (χ : E → ℝ) =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport (χ : E → ℝ)).isOpen_compl.mem_nhds hx] with z hz
      exact image_eq_zero_of_notMem_tsupport hz
    rw [hLap,hf0,greenSourceCutoffError_eq_zero (a := a) (b := u) hnear]
    ring

end WeightedCalderon.DistributionRegularity
end
