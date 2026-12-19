module

public import NativeDilationVolume
public import NativeProductDomainRestriction
public import Proof.CalderonN.GreenDilation

/-! Genuine off-diagonal native density transport for the SAME dilated product distribution. Both spatial Jacobians and the scalar lambda^(n-2) Green factor are exact, with n>=2 explicit. Actual smooth densities supply local integrability only off diagonal. No pole-column L1, tensor density, distribution reading or measure-transport certificate is assumed. Codex AI; original metric/native and pinned Mathlib/OpenAICalderon calculus retains attribution. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace CalderonN
open scoped ContDiff Distributions
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

def nativeOffDiagonalDilationTestCLM (S : Opens E) (lam : ℝ) (hlam : lam ≠ 0) :
    𝓓(nativeOffDiagonalDomain (nativeDilatedDomain S lam),ℝ) →L[ℝ]
      𝓓(nativeOffDiagonalDomain S,ℝ) :=
  nativeScalarPullbackCLM
    (nativeOffDiagonalDomain (nativeDilatedDomain S lam)) (nativeOffDiagonalDomain S)
    lam⁻¹ (inv_ne_zero hlam) (by
      intro z hz
      change lam • (lam⁻¹ • z.1) ∈ (S : Set E) ∧
        lam • (lam⁻¹ • z.2) ∈ (S : Set E) ∧ lam⁻¹ • z.1 ≠ lam⁻¹ • z.2 at hz
      change z.1 ∈ (S : Set E) ∧ z.2 ∈ (S : Set E) ∧ z.1 ≠ z.2
      refine ⟨?_,?_,fun he => hz.2.2 (congrArg (fun x : E => lam⁻¹ • x) he)⟩
      · simpa only [smul_smul,mul_inv_cancel₀ hlam,one_smul] using hz.1
      · simpa only [smul_smul,mul_inv_cancel₀ hlam,one_smul] using hz.2.1)

theorem native_product_dilation_offDiagonal_inclusion
    (S : Opens E) (lam : ℝ) (hlam : lam ≠ 0)
    (Ψ : 𝓓(nativeOffDiagonalDomain (nativeDilatedDomain S lam),ℝ)) :
    nativeProductDilationTestCLM S lam hlam
      ((TestFunction.monoCLM ℝ :
        𝓓(nativeOffDiagonalDomain (nativeDilatedDomain S lam),ℝ) →L[ℝ]
          𝓓(nativeProductDomain (nativeDilatedDomain S lam) (nativeDilatedDomain S lam),ℝ)) Ψ) =
      (TestFunction.monoCLM ℝ : 𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ]
        𝓓(nativeProductDomain S S,ℝ)) (nativeOffDiagonalDilationTestCLM S lam hlam Ψ) := by
  ext z
  rw [nativeProductDilationTestCLM_apply,
    native_test_inclusion_apply (nativeOffDiagonalDomain_le (nativeDilatedDomain S lam)),
    native_test_inclusion_apply (nativeOffDiagonalDomain_le S)]
  rfl

theorem native_dilated_green_offDiagonal_smooth
    (S : Opens E) (lam : ℝ) (hlam : lam ≠ 0) (G : E × E → ℝ)
    (hG : ContDiffOn ℝ ∞ G (OffDiagonal (S : Set E))) :
    ContDiffOn ℝ ∞ (dilatedGreen G lam) (OffDiagonal (nativeDilatedDomain S lam : Set E)) := by
  have hMap : MapsTo (fun z : E × E => (lam • z.1,lam • z.2))
      (OffDiagonal (nativeDilatedDomain S lam : Set E)) (OffDiagonal (S : Set E)) := by
    intro z hz
    refine ⟨hz.1,hz.2.1,fun he => hz.2.2 ?_⟩
    have hh := congrArg (fun x : E => lam⁻¹ • x) he
    simpa only [smul_smul,inv_mul_cancel₀ hlam,one_smul] using hh
  have hLin : ContDiff ℝ ∞ (fun z : E × E => (lam • z.1,lam • z.2)) :=
    ((lam • ContinuousLinearMap.id ℝ E).contDiff.comp contDiff_fst).prodMk
      ((lam • ContinuousLinearMap.id ℝ E).contDiff.comp contDiff_snd)
  exact contDiffOn_const.mul (hG.comp hLin.contDiffOn hMap)

theorem native_dilated_metric_green_offDiagonal_reading
    (hn : 2 ≤ n) (S : Opens E) (g : MetricField n) (hg : SmoothMetric (S : Set E) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ)) (G : E × E → ℝ)
    (hG : ContDiffOn ℝ ∞ G (OffDiagonal (S : Set E)))
    (hToff : T.comp (TestFunction.monoCLM ℝ :
        𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ)) =
      Distribution.ofFun (nativeOffDiagonalDomain S)
        (fun z : E × E => chartVolume g z.1*G z*chartVolume g z.2)
        (volume.restrict (nativeOffDiagonalDomain S : Set (E × E))) ⊤)
    (lam : ℝ) (hlam : 0 < lam) :
    (nativeDilatedProductDistribution S T lam hlam.ne').comp (TestFunction.monoCLM ℝ :
        𝓓(nativeOffDiagonalDomain (nativeDilatedDomain S lam),ℝ) →L[ℝ]
          𝓓(nativeProductDomain (nativeDilatedDomain S lam) (nativeDilatedDomain S lam),ℝ)) =
      Distribution.ofFun (nativeOffDiagonalDomain (nativeDilatedDomain S lam))
        (fun z : E × E => chartVolume (dilatedMetric g lam) z.1 *
          dilatedGreen G lam z * chartVolume (dilatedMetric g lam) z.2)
        (volume.restrict (nativeOffDiagonalDomain (nativeDilatedDomain S lam) : Set (E × E))) ⊤ := by
  let F : E × E → ℝ := fun z => chartVolume g z.1*G z*chartVolume g z.2
  let Fd : E × E → ℝ := fun z => chartVolume (dilatedMetric g lam) z.1 *
    dilatedGreen G lam z * chartVolume (dilatedMetric g lam) z.2
  have hρ := contDiffOn_metric_volume hg
  have hF : ContDiffOn ℝ ∞ F (OffDiagonal (S : Set E)) :=
    ((hρ.comp contDiff_fst.contDiffOn (fun _ hz => hz.1)).mul hG).mul
      (hρ.comp contDiff_snd.contDiffOn (fun _ hz => hz.2.1))
  have hρd := contDiffOn_metric_volume (smoothMetric_dilated hg lam)
  have hFd : ContDiffOn ℝ ∞ Fd (OffDiagonal (nativeDilatedDomain S lam : Set E)) :=
    ((hρd.comp contDiff_fst.contDiffOn (fun _ hz => hz.1)).mul
      (native_dilated_green_offDiagonal_smooth S lam hlam.ne' G hG)).mul
        (hρd.comp contDiff_snd.contDiffOn (fun _ hz => hz.2.1))
  have hLI : LocallyIntegrableOn F (nativeOffDiagonalDomain S : Set (E × E))
      (volume.restrict (nativeOffDiagonalDomain S : Set (E × E))) :=
    hF.continuousOn.locallyIntegrableOn (nativeOffDiagonalDomain S).isOpen.measurableSet
  have hLId : LocallyIntegrableOn Fd
      (nativeOffDiagonalDomain (nativeDilatedDomain S lam) : Set (E × E))
      (volume.restrict (nativeOffDiagonalDomain (nativeDilatedDomain S lam) : Set (E × E))) :=
    hFd.continuousOn.locallyIntegrableOn
      (nativeOffDiagonalDomain (nativeDilatedDomain S lam)).isOpen.measurableSet
  have hScale (z : E × E) : Fd z = lam^(n-2)*F (lam • z) := by
    dsimp only [F,Fd,dilatedGreen,chartVolume,dilatedMetric]
    rw [show lam • z = (lam • z.1,lam • z.2) from rfl]
    ring
  have hpow : lam^(n+n) = lam^(n-2)*lam^(n+2) := by
    rw [← pow_add]
    congr 1
    omega
  have hcoef : lam^(n-2)*(lam^(n+n))⁻¹ = (lam^(n+2))⁻¹ := by
    rw [hpow]
    field_simp [hlam.ne']
  ext Ψ
  let φ := nativeOffDiagonalDilationTestCLM S lam hlam.ne' Ψ
  have ha : T ((TestFunction.monoCLM ℝ : 𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ]
        𝓓(nativeProductDomain S S,ℝ)) φ) =
      ∫ z in (nativeOffDiagonalDomain S : Set (E × E)),φ z*F z := by
    change (T.comp (TestFunction.monoCLM ℝ)) φ = _
    rw [hToff,Distribution.ofFun_apply hLI]
    rfl
  change nativeDilatedProductDistribution S T lam hlam.ne' ((TestFunction.monoCLM ℝ) Ψ) = _
  rw [nativeDilatedProductDistribution_apply,native_product_dilation_offDiagonal_inclusion,ha,
    Distribution.ofFun_apply hLId]
  change (lam^(n+2))⁻¹ * (∫ z in (nativeOffDiagonalDomain S : Set (E × E)),
      Ψ (lam⁻¹ • z.1,lam⁻¹ • z.2)*F z) =
    ∫ z in (nativeOffDiagonalDomain (nativeDilatedDomain S lam) : Set (E × E)),Ψ z*Fd z
  have hJ := native_offDiagonal_dilation_integral S lam hlam
    (fun z : E × E => Ψ (lam⁻¹ • z.1,lam⁻¹ • z.2)*F z)
  have hJeq : (∫ z in
      (nativeOffDiagonalDomain (nativeDilatedDomain S lam) : Set (E × E)),Ψ z*F (lam • z)) =
      (lam^(n+n))⁻¹ * (∫ z in (nativeOffDiagonalDomain S : Set (E × E)),
        Ψ (lam⁻¹ • z.1,lam⁻¹ • z.2)*F z) := by
    simpa only [Prod.smul_fst,Prod.smul_snd,smul_smul,inv_mul_cancel₀ hlam.ne',one_smul] using hJ
  calc
    _ = lam^(n-2)*((lam^(n+n))⁻¹ * ∫ z in (nativeOffDiagonalDomain S : Set (E × E)),
        Ψ (lam⁻¹ • z.1,lam⁻¹ • z.2)*F z) := by rw [← mul_assoc,hcoef]
    _ = lam^(n-2) * ∫ z in
        (nativeOffDiagonalDomain (nativeDilatedDomain S lam) : Set (E × E)),Ψ z*F (lam • z) :=
      congrArg (fun t : ℝ => lam^(n-2)*t) hJeq.symm
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z => by
        dsimp only
        rw [hScale]
        ring

end WeightedCalderon.DistributionRegularity
end
