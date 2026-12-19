module

public import OffDiagonalNativeTensor
public import Proof.CalderonN.CompactSmoothExtension
public import Mathlib.MeasureTheory.Integral.Prod

/-! True separated-support product integrability and Fubini for a kernel smooth
ONLY off the diagonal. A genuine compact smooth germ on the actual support
rectangle proves integrability; zero test germs remove every other point.
No integrable column across a pole or abstract Fubini certificate is supplied.
Codex AI; pinned OpenAICalderon compact smooth
extension (BSD-3-Clause) and Mathlib Bochner Fubini (Apache-2.0) reused. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Distributions
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem separated_smooth_kernel_tensor_integrable
    (S Q : Opens E) (hQS : Q ≤ S) (H : E × E → ℝ)
    (hH : ContDiffOn ℝ ∞ H (CalderonN.OffDiagonal (S : Set E)))
    (f : 𝓓(S,ℝ)) (hsep : Disjoint (Q : Set E) (tsupport (f : E → ℝ)))
    (φ : 𝓓(Q,ℝ)) :
    Integrable (fun z : E × E => (φ z.1*f z.2)*H z) := by
  have hK : IsCompact (tsupport (φ : E → ℝ) ×ˢ tsupport (f : E → ℝ)) :=
    φ.hasCompactSupport.prod f.hasCompactSupport
  have hKO : tsupport (φ : E → ℝ) ×ˢ tsupport (f : E → ℝ) ⊆
      CalderonN.OffDiagonal (S : Set E) := by
    rintro z ⟨hx,hy⟩
    refine ⟨hQS (φ.tsupport_subset hx),f.tsupport_subset hy,?_⟩
    intro he
    exact Set.disjoint_left.mp hsep (φ.tsupport_subset hx) (he.symm ▸ hy)
  obtain ⟨B,hB,_hBc,W,_hW,hKW,_hWO,hBH⟩ :=
    CalderonN.exists_contDiff_extension_near_compact
      (nativeOffDiagonalDomain S).isOpen hK hKO hH
  have he (z : E × E) : (φ z.1*f z.2)*H z = (φ z.1*f z.2)*B z := by
    by_cases hz : z ∈ tsupport (φ : E → ℝ) ×ˢ tsupport (f : E → ℝ)
    · rw [hBH (hKW hz)]
    · by_cases hx : z.1 ∈ tsupport (φ : E → ℝ)
      · have hy : z.2 ∉ tsupport (f : E → ℝ) := fun hy => hz ⟨hx,hy⟩
        rw [image_eq_zero_of_notMem_tsupport hy,mul_zero,zero_mul,zero_mul]
      · rw [image_eq_zero_of_notMem_tsupport hx,zero_mul,zero_mul,zero_mul]
  have hc : Continuous (fun z : E × E => (φ z.1*f z.2)*B z) :=
    ((φ.contDiff.continuous.comp continuous_fst).mul
      (f.contDiff.continuous.comp continuous_snd)).mul hB.continuous
  have hcompact : HasCompactSupport (fun z : E × E => φ z.1*f z.2) :=
    hK.of_isClosed_subset (isClosed_tsupport _) (tensorTest_tsupport_subset φ f)
  exact (hc.integrable_of_hasCompactSupport hcompact.mul_right).congr
    (Filter.Eventually.of_forall (fun z => (he z).symm))

theorem separated_smooth_kernel_tensor_fubini
    (S Q : Opens E) (hQS : Q ≤ S) (H : E × E → ℝ)
    (hH : ContDiffOn ℝ ∞ H (CalderonN.OffDiagonal (S : Set E)))
    (f : 𝓓(S,ℝ)) (hsep : Disjoint (Q : Set E) (tsupport (f : E → ℝ)))
    (φ : 𝓓(Q,ℝ)) :
    (∫ z, (φ z.1*f z.2)*H z
      ∂volume.restrict (nativeOffDiagonalDomain S : Set (E × E))) =
      ∫ x, φ x*(∫ y, H (x,y)*f y) := by
  have hi := separated_smooth_kernel_tensor_integrable S Q hQS H hH f hsep φ
  have hz : ∀ z, z ∉ (nativeOffDiagonalDomain S : Set (E × E)) →
      (φ z.1*f z.2)*H z = 0 := by
    intro z hnot
    have ht := (separatedNativeTensorTest S Q hQS f hsep φ).tsupport_subset
    have hn : z ∉ tsupport (separatedNativeTensorTest S Q hQS f hsep φ : E × E → ℝ) :=
      fun h => hnot (ht h)
    have he := image_eq_zero_of_notMem_tsupport hn
    change φ z.1*f z.2 = 0 at he
    rw [he,zero_mul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  have hip : Integrable (fun z : E × E => (φ z.1*f z.2)*H z) (volume.prod volume) := by
    simpa only [Measure.volume_eq_prod] using hi
  rw [Measure.volume_eq_prod,integral_prod _ hip]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by
    change (∫ y, φ x*f y*H (x,y)) = φ x*(∫ y, H (x,y)*f y)
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun y => by ring))

end WeightedCalderon.DistributionRegularity
end
