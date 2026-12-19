module

public import OffDiagonalNativeTensor
public import NativeProductTestSwap
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! A genuinely symmetric native distribution has a pointwise symmetric smooth
off-diagonal reading. The native swap is an actual compact smooth test;
product-volume change of variables, ofFun injectivity and open-set full support
derive the function symmetry. No pole-column integrability or symmetry of the
reading is assumed. Codex AI. Native test-swap/support patterns
adapt Codex AI's actual constructions; Mathlib measure transport,
function distributions and open positive volume are reused, Apache-2.0. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Distributions
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

def nativeOffDiagonalTestSwap (S : Opens E) (Ψ : 𝓓(nativeOffDiagonalDomain S,ℝ)) :
    𝓓(nativeOffDiagonalDomain S,ℝ) :=
  ⟨fun z => Ψ (z.2,z.1),
    Ψ.contDiff.comp (contDiff_snd.prodMk contDiff_fst),
    Ψ.hasCompactSupport.comp_isClosedEmbedding (Homeomorph.prodComm E E).isClosedEmbedding,by
      intro z hz
      have ht := tsupport_comp_subset_preimage (Ψ : E × E → ℝ) continuous_swap hz
      have hm := Ψ.tsupport_subset ht
      exact ⟨hm.2.1,hm.1,Ne.symm hm.2.2⟩⟩

theorem nativeOffDiagonalTestSwap_apply (S : Opens E)
    (Ψ : 𝓓(nativeOffDiagonalDomain S,ℝ)) (z : E × E) :
    nativeOffDiagonalTestSwap S Ψ z = Ψ (z.2,z.1) := rfl

theorem nativeOffDiagonalTestSwap_inclusion (S : Opens E)
    (Ψ : 𝓓(nativeOffDiagonalDomain S,ℝ)) :
    (TestFunction.monoCLM ℝ : 𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ]
      𝓓(nativeProductDomain S S,ℝ)) (nativeOffDiagonalTestSwap S Ψ) =
    nativeProductTestSwap S S ((TestFunction.monoCLM ℝ :
      𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ)) Ψ) := by
  ext z
  rw [nativeProductTestSwap_apply]
  simp only [TestFunction.monoCLM_apply, nativeOffDiagonalDomain_le,
    le_refl, and_self, ite_true]
  rfl

theorem offDiagonal_integral_swap (S : Opens E) (f : E × E → ℝ) :
    (∫ z in (nativeOffDiagonalDomain S : Set (E × E)), f (z.2,z.1)) =
      ∫ z in (nativeOffDiagonalDomain S : Set (E × E)), f z := by
  have hm := (nativeOffDiagonalDomain S).isOpen.measurableSet
  have he : (nativeOffDiagonalDomain S : Set (E × E)).indicator
      (fun z => f (z.2,z.1)) =
      fun z => (nativeOffDiagonalDomain S : Set (E × E)).indicator f (z.2,z.1) := by
    funext z
    have hz : (z.2,z.1) ∈ (nativeOffDiagonalDomain S : Set (E × E)) ↔
        z ∈ (nativeOffDiagonalDomain S : Set (E × E)) := by
      change (z.2 ∈ (S : Set E) ∧ z.1 ∈ (S : Set E) ∧ z.2 ≠ z.1) ↔
        (z.1 ∈ (S : Set E) ∧ z.2 ∈ (S : Set E) ∧ z.1 ≠ z.2)
      constructor
      · intro h
        exact ⟨h.2.1,h.1,Ne.symm h.2.2⟩
      · intro h
        exact ⟨h.2.1,h.1,Ne.symm h.2.2⟩
    by_cases h : z ∈ (nativeOffDiagonalDomain S : Set (E × E))
    · simp only [Set.indicator_of_mem h, Set.indicator_of_mem (hz.mpr h)]
    · simp only [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun hs => h (hz.mp hs))]
  rw [← integral_indicator hm, ← integral_indicator hm, he]
  exact integral_prod_swap _

theorem native_offDiagonal_distribution_symmetric_reading
    (S : Opens E) (T : 𝓓'(nativeProductDomain S S,ℝ))
    (H : E × E → ℝ)
    (hH : ContDiffOn ℝ ∞ H (CalderonN.OffDiagonal (S : Set E)))
    (hT : T.comp (TestFunction.monoCLM ℝ :
        𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ)) =
      Distribution.ofFun (nativeOffDiagonalDomain S) H
        (volume.restrict (nativeOffDiagonalDomain S : Set (E × E))) ⊤)
    (hSym : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      T Ψ = T (nativeProductTestSwap S S Ψ)) :
    EqOn H (fun z => H (z.2,z.1)) (CalderonN.OffDiagonal (S : Set E)) := by
  let O := nativeOffDiagonalDomain S
  have hHs : ContDiffOn ℝ ∞ (fun z : E × E => H (z.2,z.1)) (O : Set (E × E)) :=
    hH.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn
      (fun z hz => ⟨hz.2.1,hz.1,Ne.symm hz.2.2⟩)
  have hLI : LocallyIntegrableOn H (O : Set (E × E))
      (volume.restrict (O : Set (E × E))) :=
    hH.continuousOn.locallyIntegrableOn O.isOpen.measurableSet
  have hLIs : LocallyIntegrableOn (fun z : E × E => H (z.2,z.1))
      (O : Set (E × E)) (volume.restrict (O : Set (E × E))) :=
    hHs.continuousOn.locallyIntegrableOn O.isOpen.measurableSet
  have he : Distribution.ofFun O H (volume.restrict (O : Set (E × E))) ⊤ =
      Distribution.ofFun O (fun z : E × E => H (z.2,z.1))
        (volume.restrict (O : Set (E × E))) ⊤ := by
    ext Ψ
    have hact (φ : 𝓓(O,ℝ)) :
        T ((TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ]
          𝓓(nativeProductDomain S S,ℝ)) φ) =
          ∫ z, φ z • H z ∂volume.restrict (O : Set (E × E)) := by
      change (T.comp (TestFunction.monoCLM ℝ)) φ = _
      rw [hT,Distribution.ofFun_apply hLI]
    have hs := hSym ((TestFunction.monoCLM ℝ :
      𝓓(O,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ)) Ψ)
    rw [← nativeOffDiagonalTestSwap_inclusion S Ψ] at hs
    rw [hact,hact] at hs
    rw [Distribution.ofFun_apply hLI,Distribution.ofFun_apply hLIs]
    calc
      _ = ∫ z, nativeOffDiagonalTestSwap S Ψ z • H z
          ∂volume.restrict (O : Set (E × E)) := hs
      _ = ∫ z, Ψ z • H (z.2,z.1) ∂volume.restrict (O : Set (E × E)) := by
        simpa only [nativeOffDiagonalTestSwap_apply] using
          offDiagonal_integral_swap S (fun z => Ψ z • H (z.2,z.1))
  have hae := Distribution.ofFun_injective hLI hLIs he
  have hae' : H =ᵐ[volume.restrict (O : Set (E × E))]
      (fun z => H (z.2,z.1)) := by
    simpa only [Measure.restrict_restrict O.isOpen.measurableSet,inter_self] using hae
  exact Measure.eqOn_open_of_ae_eq hae' O.isOpen hH.continuousOn hHs.continuousOn

end WeightedCalderon.DistributionRegularity
end
