module
public import PhysicalBoundaryVolumeNull
public import PhysicalSmoothTestGradient

/-! The literal enlarged-domain integral splits over its two true open
physical sides. The actual smooth interface is proved null, disjointness
and coverage are derived from the actual exterior definition, and real
integrability is retained. Classical test gradients vanish outside their
true support by the actual Frechet derivative support theorem.
Codex AI; actual atlas-nullness and pinned Mathlib
set-integral/restriction/calculus proofs are reused with attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open MeasureTheory Set Filter TopologicalSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped ENNReal Sobolev Topology
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

theorem physicalInterface_union_ae_enlarged
    (D Dhat : SmoothBoundedDomain (m+1)) (O : Opens (Space (m+1)))
    (hClosure : closure (D.carrier : Set (Space (m+1)))⊆Dhat.carrier)
    (hExterior : (O : Set (Space (m+1))) =
      (Dhat.carrier : Set (Space (m+1))) \ closure (D.carrier : Set (Space (m+1)))) :
    ((D.carrier : Set (Space (m+1))) ∪ (O : Set (Space (m+1))))
      =ᵐ[(volume : Measure (Space (m+1)))] (Dhat.carrier : Set (Space (m+1))) := by
  have hnf : ∀ᵐ x ∂(volume : Measure (Space (m+1))),
      x∉frontier (D.carrier : Set (Space (m+1))) :=
    compl_mem_ae_iff.mpr (volume_frontier_smoothBoundedDomain D)
  filter_upwards [hnf] with x hn
  apply propext
  constructor
  · rintro (hxD|hxO)
    · exact hClosure (subset_closure hxD)
    · rw [hExterior] at hxO
      exact hxO.1
  · intro hx
    by_cases hxD : x∈D.carrier
    · exact Or.inl hxD
    · apply Or.inr
      rw [hExterior]
      refine ⟨hx,?_⟩
      intro hc
      apply hn
      rw [D.carrier.isOpen.frontier_eq]
      exact ⟨hc,hxD⟩

theorem physicalInterface_integral_split
    (D Dhat : SmoothBoundedDomain (m+1)) (O : Opens (Space (m+1)))
    (hClosure : closure (D.carrier : Set (Space (m+1)))⊆Dhat.carrier)
    (hExterior : (O : Set (Space (m+1))) =
      (Dhat.carrier : Set (Space (m+1))) \ closure (D.carrier : Set (Space (m+1))))
    (f : Space (m+1) → ℝ)
    (hf : Integrable f (SobolevSpace.domainMeasure (m+1)
      (Dhat.carrier : Set (Space (m+1))))) :
    (∫ x,f x ∂SobolevSpace.domainMeasure (m+1) (Dhat.carrier : Set (Space (m+1)))) =
      (∫ x,f x ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) +
      (∫ x,f x ∂SobolevSpace.domainMeasure (m+1) (O : Set (Space (m+1)))) := by
  have hd : (D.carrier : Set (Space (m+1)))⊆Dhat.carrier :=
    subset_closure.trans hClosure
  have ho : (O : Set (Space (m+1)))⊆Dhat.carrier := by
    rw [hExterior]
    exact sdiff_subset
  have hdis : Disjoint (D.carrier : Set (Space (m+1))) (O : Set (Space (m+1))) := by
    rw [hExterior]
    apply disjoint_left.mpr
    intro x hxD hxO
    exact hxO.2 (subset_closure hxD)
  change (∫ x in (Dhat.carrier : Set (Space (m+1))),f x) =
    (∫ x in (D.carrier : Set (Space (m+1))),f x) +
      (∫ x in (O : Set (Space (m+1))),f x)
  exact (setIntegral_congr_set
    (physicalInterface_union_ae_enlarged D Dhat O hClosure hExterior)).symm.trans
      (setIntegral_union hdis O.isOpen.measurableSet (hf.mono_measure (Measure.restrict_mono hd le_rfl))
        (hf.mono_measure (Measure.restrict_mono ho le_rfl)))

theorem physicalSmoothTest_gradient_zero_off_support
    (W : Set (Space (m+1)))
    (φ : TestFunctionOn (m+1) (univ : Set (Space (m+1))))
    (hφ : tsupport φ.1.toFun⊆W) (x : Space (m+1)) (hx : x∉W) :
    gradient φ.1.toFun x=0 := by
  have hnot : x∉tsupport φ.1.toFun := fun hs => hx (hφ hs)
  have hf : fderiv ℝ φ.1.toFun x=0 := fderiv_of_notMem_tsupport ℝ hnot
  ext i
  rw [PDE.gradient_apply_eq_partialDeriv]
  change PDE.partialDeriv i φ.1.toFun x=(0 : ℝ)
  unfold PDE.partialDeriv
  rw [hf]
  simp

end WeightedCalderon.PhysicalExterior
