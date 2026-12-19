module
public import DistinctPointTwoCutoffRooms
public import TwoCutoffKernelCrossRepresentation

/-! Genuine kernel rectangles for ANY fixed symmetric H01 source satisfying
the TRUE local all-cutoff-H01 matrix equation in an actual regular window.
The two-room geometry and actual homogeneous block are CONSTRUCTED, retaining
all derivative commutator terms until genuine constant cutoff germs remove
them. Both whole rough-L2 cross readings represent the SAME original Q.
No Green/kernel/local homogeneous-block certificate is supplied.
This generic auxiliary theorem is instantiated by the actual measured
enlarged source, whose true local equation is derived separately.
Codex AI; adapts the attributed separately reviewed
fixed native matrix rectangle proof, actual cutoff graph calculus and
homogeneous Hilbert/Riesz/Morrey kernel construction. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev InnerProductSpace Distributions ContDiff
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

theorem exists_actual_local_symmetric_source_kernel_rectangle
    (D : SmoothBoundedDomain (m+1))
    (C : CalderonN.MetricField (m+1)) (hC : CalderonN.SmoothMetric univ C)
    (Q : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1))))
    (hQSym : ∀ F H,⟪baseCoordCLM (Q F),H⟫_ℝ=⟪F,baseCoordCLM (Q H)⟫_ℝ)
    (T : Set (Space (m+1))) (hT : IsOpen T) (hTD : T⊆D.carrier)
    (hQLocal : ∀ F,∀ σ : 𝓓((⊤ : Opens (Space (m+1))),ℝ),
      tsupport σ.toFun⊆T →
      ∀ v : Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1))),
        variableCoeffForm (multiplicationCoefficientOperator
          (w1MatrixBase (globalSmoothTensorGraph D C hC 1))) (Q F)
          (cutoffH10 D.carrier.isOpen σ v)=
        loadFunctional F (cutoffH10 D.carrier.isOpen σ v))
    (x y : Space (m+1)) (hx : x∈T) (hy : y∈T) (hne : x≠y) :
    ∃ (V W : Opens (Space (m+1))),
      x∈V ∧ y∈W ∧
      IsCompact (closure (V : Set (Space (m+1)))) ∧
      IsCompact (closure (W : Set (Space (m+1)))) ∧
      closure (V : Set (Space (m+1)))⊆T ∧
      closure (W : Set (Space (m+1)))⊆T ∧
      Disjoint (closure (V : Set (Space (m+1))))
        (closure (W : Set (Space (m+1)))) ∧
      ∃ H : Space (m+1) × Space (m+1) → ℝ,
        ContDiff ℝ ∞ H ∧ HasCompactSupport H ∧
        (∀ a b,H (a,b)=H (b,a)) ∧
        (∀ a,MemLp (fun b => H (a,b)) 2
          (SobolevSpace.domainMeasure (m+1) (W : Set (Space (m+1))))) ∧
        (∀ b,MemLp (fun a => H (a,b)) 2
          (SobolevSpace.domainMeasure (m+1) (V : Set (Space (m+1))))) ∧
        (∀ F : DerivLp (m+1) 2 (W : Set (Space (m+1))),
          ∃ f : Space (m+1) → ℝ,ContDiff ℝ ∞ f ∧
            f =ᵐ[SobolevSpace.domainMeasure (m+1) (V : Set (Space (m+1)))]
              (baseCoordCLM (Q (sourceExtension (D.carrier : Set (Space (m+1)))
                (W : Set (Space (m+1))) W.isOpen.measurableSet F)) :
                  Space (m+1) → ℝ) ∧
            ∀ a,Integrable (fun b => F b*H (a,b))
              (SobolevSpace.domainMeasure (m+1) (W : Set (Space (m+1)))) ∧
              (∫ b,F b*H (a,b) ∂SobolevSpace.domainMeasure (m+1)
                (W : Set (Space (m+1))))=f a) ∧
        (∀ F : DerivLp (m+1) 2 (V : Set (Space (m+1))),
          ∃ f : Space (m+1) → ℝ,ContDiff ℝ ∞ f ∧
            f =ᵐ[SobolevSpace.domainMeasure (m+1) (W : Set (Space (m+1)))]
              (baseCoordCLM (Q (sourceExtension (D.carrier : Set (Space (m+1)))
                (V : Set (Space (m+1))) V.isOpen.measurableSet F)) :
                  Space (m+1) → ℝ) ∧
            ∀ a,Integrable (fun b => F b*H (a,b))
              (SobolevSpace.domainMeasure (m+1) (V : Set (Space (m+1)))) ∧
              (∫ b,F b*H (a,b) ∂SobolevSpace.domainMeasure (m+1)
                (V : Set (Space (m+1))))=f a) := by
  let A := w1MatrixBase (globalSmoothTensorGraph D C hC 1)
  obtain ⟨χ,η,ρ,ψ,V0,W0,Z,hZ,V,W,hV0D,hW0D,hRoomsT,
    hχV0,hχW0,hηV0,hηW0,hzero,hρRooms,hρone,hψZ,
    hxV,hyW,hVV0,hWW0,hψV,hψW,hVc,hWc,hVT,hWT,hSep,_hRanges⟩ :=
      exists_distinct_point_two_cutoff_rooms D T hT hTD x y hx hy hne
  have hVD := hVV0.trans hV0D
  have hWD := hWW0.trans hW0D
  have hψD : tsupport ψ.toFun⊆(D.carrier : Set (Space (m+1))) := by
    intro z hz
    have hzρ : z∈tsupport ρ.toFun := by
      apply subset_tsupport ρ.toFun
      change ρ.toFun z≠0
      rw [hρone (hψZ hz)]
      exact one_ne_zero
    exact (hρRooms hzρ).elim (fun h => hV0D h) (fun h => hW0D h)
  let R := symmetricTwoCutoffSource D Q χ η
  have hSym : ∀ F H,⟪baseCoordCLM (R F),H⟫_ℝ =
      ⟪F,baseCoordCLM (R H)⟫_ℝ :=
    symmetricTwoCutoffSource_selfadjoint D Q
      hQSym χ η
  have hHom : ∀ F,∀ σ : 𝓓((⊤ : Opens (Space (m+1))),ℝ),
      tsupport σ.toFun⊆(V0 : Set (Space (m+1)))∪(W0 : Set (Space (m+1))) →
      ∀ v : Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1))),
        variableCoeffForm (multiplicationCoefficientOperator A) (R F)
          (cutoffH10 D.carrier.isOpen σ v)=0 :=
    symmetricTwoCutoffSource_homogeneous D A Q T hQLocal
      V0 W0 hV0D hW0D hRoomsT χ η hχV0 hχW0 hηV0 hηW0 hzero
  obtain ⟨K,hK,hKsym,hRep⟩ := actual_symmetric_homogeneous_collar_kernel_representation
    D C hC R hSym ((V0 : Set (Space (m+1)))∪(W0 : Set (Space (m+1))))
      hHom ρ hρRooms Z hZ hρone ψ hψZ
  let H := fun z : Space (m+1) × Space (m+1) => ψ.toFun z.1*ψ.toFun z.2*K z
  obtain ⟨hH,hHc⟩ := smooth_compact_interior_kernel_localization D K hK ψ hψD
  have hHsym (a b : Space (m+1)) : H (a,b)=H (b,a) := by
    change ψ.toFun a*ψ.toFun b*K (a,b)=ψ.toFun b*ψ.toFun a*K (b,a)
    rw [hKsym a b]
    ring
  letI : IsFiniteMeasure (SobolevSpace.domainMeasure (m+1) (W : Set (Space (m+1)))) :=
    ⟨by
      rw [SobolevSpace.domainMeasure,Measure.restrict_apply_univ]
      exact (measure_mono hWD).trans_lt (D.bounded.measure_lt_top (μ := volume))⟩
  letI : IsFiniteMeasure (SobolevSpace.domainMeasure (m+1) (V : Set (Space (m+1)))) :=
    ⟨by
      rw [SobolevSpace.domainMeasure,Measure.restrict_apply_univ]
      exact (measure_mono hVD).trans_lt (D.bounded.measure_lt_top (μ := volume))⟩
  have hForward := two_cutoff_kernel_cross_representation
    D Q χ η ψ hψD V hVD (W : Set (Space (m+1))) W.isOpen.measurableSet hWD
      (fun z hz => hχV0 (hVV0 hz)) (fun z hz => hχW0 (hWW0 hz))
      (fun z hz => hηW0 (hWW0 hz)) hψV hψW K hK hRep
  have hSwap := symmetricTwoCutoffSource_swap D Q χ η
  have hReverse := two_cutoff_kernel_cross_representation
    D Q η χ ψ hψD W hWD (V : Set (Space (m+1))) V.isOpen.measurableSet hVD
      (fun z hz => hηW0 (hWW0 hz)) (fun z hz => hηV0 (hVV0 hz))
      (fun z hz => hχV0 (hVV0 hz)) hψW hψV K hK
        (by intro F; simpa only [R,hSwap] using hRep F)
  refine ⟨V,W,hxV,hyW,hVc,hWc,hVT,hWT,hSep,H,hH,hHc,hHsym,?_,?_,
    hForward,hReverse⟩
  · intro a
    exact (hH.prod_right_slice a).continuous.memLp_of_hasCompactSupport
      (hHc.prod_right_slice a)
  · intro b
    have heq : (fun a => H (a,b))=(fun a => H (b,a)) :=
      funext (fun a => hHsym a b)
    rw [heq]
    exact (hH.prod_right_slice b).continuous.memLp_of_hasCompactSupport
      (hHc.prod_right_slice b)

end WeightedCalderon.PhysicalExterior
