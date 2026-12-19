module
public import InteriorKernelCutoff
public import TwoCutoffSupportedReadout
public import SourceExtensionIntegrablePairing
public import SmoothCompactKernelL2Readout

/-! The actual localized two-room kernel represents the ORIGINAL source
Q on a cross room for EVERY rough supported L2 load. The genuine
source-extension integrability is retained. A real interior compact
localization of the within-closure kernel constructs one ambient smooth
compact kernel; its actual L2/Riesz integral is globally smooth for
every rough source. No source reading or kernel regularity conclusion
is assumed. Codex AI; attributed same-Q cutoff
readout, supported pairing and compact-kernel L2 calculus are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev InnerProductSpace Distributions ContDiff
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

theorem two_cutoff_kernel_cross_representation
    (D : SmoothBoundedDomain (m+1))
    (Q : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1))))
    (χ η ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (hψD : tsupport ψ.toFun⊆(D.carrier : Set (Space (m+1))))
    (V : Opens (Space (m+1))) (hVD : (V : Set (Space (m+1)))⊆D.carrier)
    (J : Set (Space (m+1))) (hJ : MeasurableSet J) (hJD : J⊆D.carrier)
    (hχV : EqOn χ.toFun (fun _ => 1) (V : Set (Space (m+1))))
    (hχJ : EqOn χ.toFun (fun _ => 0) J)
    (hηJ : EqOn η.toFun (fun _ => 1) J)
    (hψV : EqOn ψ.toFun (fun _ => 1) (V : Set (Space (m+1))))
    (hψJ : EqOn ψ.toFun (fun _ => 1) J)
    (K : Space (m+1) × Space (m+1) → ℝ)
    (hK : ContDiffOn ℝ ∞ K (closure (D.carrier : Set (Space (m+1))) ×ˢ
      closure (D.carrier : Set (Space (m+1)))))
    (hRep : ∀ F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))),
      (∀ x,Integrable (fun y => F y*K (x,y))
        (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))))) ∧
      (fun x => ∫ y,F y*K (x,y) ∂SobolevSpace.domainMeasure (m+1)
        (D.carrier : Set (Space (m+1))))
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
          fun x => ψ.toFun x*baseCoordCLM
            (symmetricTwoCutoffSource D Q χ η (mulLpLeft
              (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) ψ) F)) x) :
    let H := fun z : Space (m+1) × Space (m+1) => ψ.toFun z.1*ψ.toFun z.2*K z
    ∀ F : DerivLp (m+1) 2 J,∃ f : Space (m+1) → ℝ,
      ContDiff ℝ ∞ f ∧
      f =ᵐ[SobolevSpace.domainMeasure (m+1) (V : Set (Space (m+1)))]
        (baseCoordCLM
          (Q (sourceExtension (D.carrier : Set (Space (m+1))) J hJ F)) :
            Space (m+1) → ℝ) ∧
      ∀ x,Integrable (fun y => F y*H (x,y))
        (SobolevSpace.domainMeasure (m+1) J) ∧
        (∫ y,F y*H (x,y) ∂SobolevSpace.domainMeasure (m+1) J)=f x := by
  dsimp only
  let H := fun z : Space (m+1) × Space (m+1) => ψ.toFun z.1*ψ.toFun z.2*K z
  obtain ⟨hH,hHc⟩ := smooth_compact_interior_kernel_localization D K hK ψ hψD
  letI : IsFiniteMeasure (SobolevSpace.domainMeasure (m+1) J) := ⟨by
    rw [SobolevSpace.domainMeasure,Measure.restrict_apply_univ]
    exact (measure_mono hJD).trans_lt (D.bounded.measure_lt_top (μ := volume))⟩
  intro F
  let f := smoothCompactKernelReading (SobolevSpace.domainMeasure (m+1) J) H hH hHc F
  have hInt (x : Space (m+1)) :
      Integrable (fun y => F y*H (x,y)) (SobolevSpace.domainMeasure (m+1) J) ∧
      (∫ y,F y*H (x,y) ∂SobolevSpace.domainMeasure (m+1) J)=f x := by
    have hi := smoothCompactKernelReading_integral
      (SobolevSpace.domainMeasure (m+1) J) H hH hHc F x
    have hcomm : (fun y => H (x,y)*F y)
        =ᵐ[SobolevSpace.domainMeasure (m+1) J] fun y => F y*H (x,y) :=
      .of_forall (fun y => mul_comm _ _)
    exact ⟨hi.1.congr hcomm,(integral_congr_ae hcomm).symm.trans hi.2.symm⟩
  refine ⟨f,smoothCompactKernelReading_contDiff
    (SobolevSpace.domainMeasure (m+1) J) H hH hHc F,?_,hInt⟩
  let F0 := sourceExtension (D.carrier : Set (Space (m+1))) J hJ F
  have hRaw := ae_restrict_of_ae_restrict_of_subset hVD (hRep F0).2
  have hRead := localizedTwoCutoffSource_cross_readout
    D Q V hVD J hJ χ η ψ hχV hχJ hηJ hψV hψJ F
  have hPair (x : Space (m+1)) := sourceExtension_integrable_pairing
    (D.carrier : Set (Space (m+1))) J hJ hJD F (fun y => K (x,y))
      ((hRep F0).1 x)
  have hHK (x : Space (m+1)) (hx : x∈V) :
      (fun y => F y*H (x,y)) =ᵐ[SobolevSpace.domainMeasure (m+1) J]
        fun y => F y*K (x,y) := by
    filter_upwards [ae_restrict_mem hJ] with y hy
    change F y*(ψ.toFun x*ψ.toFun y*K (x,y))=F y*K (x,y)
    rw [hψV hx,hψJ hy,one_mul,one_mul]
  have hmem := ae_restrict_mem (μ := (volume : Measure (Space (m+1))))
    V.isOpen.measurableSet
  filter_upwards [hRaw,hRead,hmem] with x hraw hread hx
  exact (hInt x).2.symm.trans ((integral_congr_ae (hHK x hx)).trans
    ((hPair x).2.symm.trans (hraw.trans hread)))

end WeightedCalderon.PhysicalExterior
