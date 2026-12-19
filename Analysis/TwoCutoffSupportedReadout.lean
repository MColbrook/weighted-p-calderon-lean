module
public import TwoCutoffSymmetricSource
public import SourceExtension

/-! Exact supported-source readout of the genuine two-cutoff block.
Actual L2 source extension and native multiplier representatives prove
the input cutoffs fix or annihilate the source. Actual constant-room
whole weak-graph locality identifies the block with the ORIGINAL Q on
the other room. The extra localization is absorbed in its real plateau.
Codex AI; pinned multiplier/source extension,
native graph uniqueness and genuine cutoff restriction are attributed. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev InnerProductSpace Distributions
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

theorem native_cutoff_sourceExtension_const
    (D : SmoothBoundedDomain (m+1))
    (J : Set (Space (m+1))) (hJ : MeasurableSet J)
    (χ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (c : ℝ)
    (hχ : EqOn χ.toFun (fun _ => c) J)
    (F : DerivLp (m+1) 2 J) :
    mulLpLeft (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) χ)
      (sourceExtension (D.carrier : Set (Space (m+1))) J hJ F) =
      c • sourceExtension (D.carrier : Set (Space (m+1))) J hJ F := by
  let f := sourceExtension (D.carrier : Set (Space (m+1))) J hJ F
  apply Lp.ext
  filter_upwards
    [mulLpLeft_apply_ae (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) χ) f,
     testFunctionLpTop_apply_ae (Ω := (D.carrier : Set (Space (m+1)))) χ,
     sourceExtension_ae (D.carrier : Set (Space (m+1))) J hJ F,
     Lp.coeFn_smul c f] with x hm hχx hf hs
  change _ = (c • f : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1)))) x
  rw [hm,hχx,hs]
  change χ.toFun x*f x=c*f x
  change f x=J.indicator (F : Space (m+1) → ℝ) x at hf
  by_cases hx : x∈J
  · rw [hχ hx]
  · rw [hf,indicator_of_notMem hx]
    ring

theorem symmetricTwoCutoffSource_swap
    (D : SmoothBoundedDomain (m+1))
    (Q : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1))))
    (χ η : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) :
    symmetricTwoCutoffSource D Q χ η = symmetricTwoCutoffSource D Q η χ := by
  unfold symmetricTwoCutoffSource
  exact add_comm _ _

theorem symmetricTwoCutoffSource_restrict_supported_source
    (D : SmoothBoundedDomain (m+1))
    (Q : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1))))
    (V : Opens (Space (m+1))) (hVD : (V : Set (Space (m+1)))⊆D.carrier)
    (J : Set (Space (m+1))) (hJ : MeasurableSet J)
    (χ η : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (hχV : EqOn χ.toFun (fun _ => 1) (V : Set (Space (m+1))))
    (hχJ : EqOn χ.toFun (fun _ => 0) J)
    (hηJ : EqOn η.toFun (fun _ => 1) J)
    (F : DerivLp (m+1) 2 J) :
    restrictCLM V.isOpen.measurableSet hVD
      (symmetricTwoCutoffSource D Q χ η
        (sourceExtension (D.carrier : Set (Space (m+1))) J hJ F)).val =
    restrictCLM V.isOpen.measurableSet hVD
      (Q (sourceExtension (D.carrier : Set (Space (m+1))) J hJ F)).val := by
  have hηF := native_cutoff_sourceExtension_const D J hJ η 1 hηJ F
  have hχF := native_cutoff_sourceExtension_const D J hJ χ 0 hχJ F
  simp only [one_smul] at hηF
  simp only [zero_smul] at hχF
  change restrictCLM V.isOpen.measurableSet hVD
    (cutoffH10 D.carrier.isOpen χ
      (Q (mulLpLeft (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) η)
        (sourceExtension (D.carrier : Set (Space (m+1))) J hJ F)))+
     cutoffH10 D.carrier.isOpen η
      (Q (mulLpLeft (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) χ)
        (sourceExtension (D.carrier : Set (Space (m+1))) J hJ F)))).val = _
  rw [hηF,hχF,map_zero,map_zero,add_zero]
  exact (cutoffH10_restrict_const D V hVD χ 1 hχV _).trans (by rw [one_smul])

theorem localizedTwoCutoffSource_cross_readout
    (D : SmoothBoundedDomain (m+1))
    (Q : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1))))
    (V : Opens (Space (m+1))) (hVD : (V : Set (Space (m+1)))⊆D.carrier)
    (J : Set (Space (m+1))) (hJ : MeasurableSet J)
    (χ η ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (hχV : EqOn χ.toFun (fun _ => 1) (V : Set (Space (m+1))))
    (hχJ : EqOn χ.toFun (fun _ => 0) J)
    (hηJ : EqOn η.toFun (fun _ => 1) J)
    (hψV : EqOn ψ.toFun (fun _ => 1) (V : Set (Space (m+1))))
    (hψJ : EqOn ψ.toFun (fun _ => 1) J)
    (F : DerivLp (m+1) 2 J) :
    (fun x => ψ.toFun x*baseCoordCLM
      (symmetricTwoCutoffSource D Q χ η (mulLpLeft
        (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) ψ)
          (sourceExtension (D.carrier : Set (Space (m+1))) J hJ F))) x)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (V : Set (Space (m+1)))]
        (baseCoordCLM
          (Q (sourceExtension (D.carrier : Set (Space (m+1))) J hJ F)) :
            Space (m+1) → ℝ) := by
  have hψF := native_cutoff_sourceExtension_const D J hJ ψ 1 hψJ F
  rw [one_smul] at hψF
  rw [hψF]
  let f := sourceExtension (D.carrier : Set (Space (m+1))) J hJ F
  have hr := symmetricTwoCutoffSource_restrict_supported_source
    D Q V hVD J hJ χ η hχV hχJ hηJ F
  have hL := restrictCLM_apply_ae V.isOpen.measurableSet hVD
    (symmetricTwoCutoffSource D Q χ η f).val (baseIndex (m+1) 1)
  have hR := restrictCLM_apply_ae V.isOpen.measurableSet hVD
    (Q f).val (baseIndex (m+1) 1)
  rw [hr] at hL
  have hm := ae_restrict_mem (μ := (volume : Measure (Space (m+1))))
    V.isOpen.measurableSet
  filter_upwards [hL,hR,hm] with x hl hx hxV
  change _ = baseCoordCLM (Q f) x
  rw [hψV hxV,one_mul]
  exact hl.symm.trans hx

end WeightedCalderon.PhysicalExterior
