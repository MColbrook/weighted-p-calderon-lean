module
public import ExteriorPhysicalMatrixForm
public import CompactPositiveMatrixEllipticity

/-! Actual continuous SPD coefficients produce the native L-infinity matrix,
its symmetry, spatial ellipticity and literal exterior integral form.
Compact positive minima derive all constants. No coefficient realization,
matrix-form or coercivity certificate is a final input to the compact factory.
The genuine full partial-Dirichlet Poincare inequality is explicit at this
generic step and is constructed by the physical source factory separately.
Codex AI; accepted compact matrix extrema and
generic native coefficient proofs retain their original attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.DistributionRegularity
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

theorem generic_exteriorMatrixEntryLp_symmetric
    (O : Opens (ℝ^(m+1))) (a : ℝ^(m+1) → Matrix (Fin (m+1)) (Fin (m+1)) ℝ)
    (ha : Continuous a) {lo hi : ℝ}
    (he : TauCeti.PDE.UniformlyEllipticOn (O : Set (ℝ^(m+1))) a lo hi)
    (hpos : ∀ x ∈ (O : Set (ℝ^(m+1))),(a x).PosDef) :
    AESymmetricCoefficient (genericMatrixEntryLp O ha he) := by
  intro i j
  filter_upwards [genericMatrixEntryLp_ae O ha he i j,
    genericMatrixEntryLp_ae O ha he j i,
    ae_restrict_mem O.isOpen.measurableSet] with x hij hji hx
  rw [hij,hji]
  have hs := (hpos x hx).isHermitian
  change (a x).conjTranspose = a x at hs
  have h := congrArg (fun M : Matrix (Fin (m+1)) (Fin (m+1)) ℝ => M i j) hs
  simpa only [Matrix.conjTranspose_apply,star_trivial] using h.symm

theorem exteriorContinuousMatrixForm_integral
    (O : Opens (ℝ^(m+1)))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (ℝ^(m+1)))]
    (S : Set (ℝ^(m+1))) (a : ℝ^(m+1) → Matrix (Fin (m+1)) (Fin (m+1)) ℝ)
    (ha : Continuous a) {lo hi : ℝ}
    (he : TauCeti.PDE.UniformlyEllipticOn (O : Set (ℝ^(m+1))) a lo hi)
    (u v : partialDirichletH1 O S) :
    Integrable (fun x => ∑ i,∑ j,a x i j *
      (wkpGradientCLM (u : HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1)))) x) j *
      (wkpGradientCLM (v : HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1)))) x) i)
        (SobolevSpace.domainMeasure (m+1) (O : Set (ℝ^(m+1)))) ∧
    exteriorMatrixForm O S (genericMatrixEntryLp O ha he) u v =
      ∫ x,∑ i,∑ j,a x i j *
        (wkpGradientCLM (u : HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1)))) x) j *
        (wkpGradientCLM (v : HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1)))) x) i
          ∂SobolevSpace.domainMeasure (m+1) (O : Set (ℝ^(m+1))) := by
  have h := exteriorMatrixForm_integral O S (genericMatrixEntryLp O ha he) u v
  have hrep : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) (O : Set (ℝ^(m+1))),
      ∀ i j,genericMatrixEntryLp O ha he i j x=a x i j :=
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => genericMatrixEntryLp_ae O ha he i j))
  have heq : (fun x => ∑ i,∑ j,genericMatrixEntryLp O ha he i j x *
      (wkpGradientCLM (u : HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1)))) x) j *
      (wkpGradientCLM (v : HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1)))) x) i)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (O : Set (ℝ^(m+1)))]
    fun x => ∑ i,∑ j,a x i j *
      (wkpGradientCLM (u : HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1)))) x) j *
      (wkpGradientCLM (v : HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1)))) x) i := by
    filter_upwards [hrep] with x hx
    simp only [hx]
  exact ⟨h.1.congr heq,h.2.trans (integral_congr_ae heq)⟩

theorem exists_coercive_exterior_form_of_compactSPD
    (O : Opens (ℝ^(m+1))) (hOb : Bornology.IsBounded (O : Set (ℝ^(m+1))))
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (ℝ^(m+1)))]
    (S : Set (ℝ^(m+1))) (a : ℝ^(m+1) → Matrix (Fin (m+1)) (Fin (m+1)) ℝ)
    (ha : Continuous a) (hpos : ∀ x ∈ closure (O : Set (ℝ^(m+1))),(a x).PosDef)
    (hP : ∃ C : ℝ,0<C ∧ ∀ u : partialDirichletH1 O S,‖u‖≤
      C*‖wkpGradientCLM (u : HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1))))‖) :
    ∃ (lo hi : ℝ) (he : TauCeti.PDE.UniformlyEllipticOn (O : Set (ℝ^(m+1))) a lo hi),
      AESymmetricCoefficient (genericMatrixEntryLp O ha he) ∧
      IsCoercive (exteriorMatrixForm O S (genericMatrixEntryLp O ha he)) ∧
      ∀ u v : partialDirichletH1 O S,
        Integrable (fun x => ∑ i,∑ j,a x i j *
          (wkpGradientCLM (u : HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1)))) x) j *
          (wkpGradientCLM (v : HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1)))) x) i)
            (SobolevSpace.domainMeasure (m+1) (O : Set (ℝ^(m+1)))) ∧
        exteriorMatrixForm O S (genericMatrixEntryLp O ha he) u v =
          ∫ x,∑ i,∑ j,a x i j *
            (wkpGradientCLM (u : HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1)))) x) j *
            (wkpGradientCLM (v : HkSpaceOn (m+1) 1 (O : Set (ℝ^(m+1)))) x) i
              ∂SobolevSpace.domainMeasure (m+1) (O : Set (ℝ^(m+1))) := by
  obtain ⟨lo,hi,heCl⟩ := exists_uniformlyEllipticOn_of_compact_posDef
    (closure (O : Set (ℝ^(m+1)))) hOb.isCompact_closure a ha.continuousOn hpos
  let he := heCl.mono_set subset_closure
  obtain ⟨C,hC,hP⟩ := hP
  refine ⟨lo,hi,he,generic_exteriorMatrixEntryLp_symmetric O a ha he
    (fun x hx => hpos x (subset_closure hx)),?_,?_⟩
  · exact exteriorMatrixForm_isCoercive_of_poincare O S (genericMatrixEntryLp O ha he)
      (genericMatrixEntryLp_elliptic O ha he) C hC hP
  · exact exteriorContinuousMatrixForm_integral O S a ha he

end WeightedCalderon.PhysicalExterior
