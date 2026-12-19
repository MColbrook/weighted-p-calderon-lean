module

public import SuperquadraticUnionH1
public import NativeBaseLocalization

/-! A true local weighted-form readout that may CROSS the physical boundary
has genuine zero trace after multiplication by an actual compact collar cutoff.
The result is derived by density of the actual zero-trace tests and closedness
of H10, with exact Sobolev base readouts. No global H1 state, global lower
tensor bound, desired trace certificate or boundary regularity is assumed.
Author: Codex AI. Reuses pinned Apache-2.0 PDEAtlas
actual H1 cutoff/zero extension/restriction and Mathlib dense closure. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.SuperquadraticSource

open Filter MeasureTheory Set TopologicalSpace
open WeightedCalderon.WeakProblem
open SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev Topology

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual ambient compact-cutoff graph, restricted to the physical domain. -/
def cutoffReadoutH1
    (D : SmoothBoundedDomain (m+1)) (V : Set (Space (m+1))) (hV : IsOpen V)
    (ψ : Friedrichs.NativeTest (m+1)) (hψ : tsupport ψ.toFun ⊆ V)
    (I : E →L[ℝ] H¹(V)) : E →L[ℝ] H¹((D.carrier : Set (Space (m+1)))) :=
  ((ZeroTrace.zeroExtendH10ToSupersetH1 hV D.carrier.isOpen).comp
    (cutoffH1ToH10 hV ψ hψ)).comp I

theorem cutoffReadoutH1_base
    (D : SmoothBoundedDomain (m+1)) (V : Set (Space (m+1))) (hV : IsOpen V)
    (ψ : Friedrichs.NativeTest (m+1)) (hψ : tsupport ψ.toFun ⊆ V)
    (I : E →L[ℝ] H¹(V)) (z : E) :
    (wkpBaseCoordinateCLM (cutoffReadoutH1 D V hV ψ hψ I z) : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
        fun x => ψ.toFun x * wkpBaseCoordinateCLM (I z) x := by
  let U := Friedrichs.nativeGlobalH1Cutoff hV ψ hψ (I z)
  have hg := Friedrichs.nativeGlobalH1Cutoff_base_ae hV ψ hψ (I z)
  have hm : SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))) ≤
      SobolevSpace.domainMeasure (m+1) univ :=
    Measure.restrict_mono (subset_univ _) (le_refl _)
  have hgΩ := hg.filter_mono (MeasureTheory.ae_mono hm)
  have hr := restrictCLM_apply_ae (n := m+1) (k := 1) (p := (2 : ENNReal))
    D.carrier.isOpen.measurableSet (subset_univ (D.carrier : Set (Space (m+1))))
    U (baseIndex (m+1) 1)
  exact hr.trans hgΩ

/-- The literal compact product test is still supported inside the physical domain. -/
def cutoffPhysicalTest
    (D : SmoothBoundedDomain (m+1)) (ψ : Friedrichs.NativeTest (m+1))
    (φ : SmoothTest D.carrier) :
    TestFunctionOn (m+1) (D.carrier : Set (Space (m+1))) :=
  ⟨⟨fun x => ψ.toFun x * φ x,ψ.contDiff.mul φ.contDiff,
      φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _)
        tsupport_mul_subset_right,subset_univ _⟩,
    tsupport_mul_subset_right.trans φ.tsupport_subset⟩

theorem cutoffReadoutH1_on_test
    (D : SmoothBoundedDomain (m+1)) (V : Set (Space (m+1))) (hV : IsOpen V)
    (ψ : Friedrichs.NativeTest (m+1)) (hψ : tsupport ψ.toFun ⊆ V)
    (e : SmoothTest D.carrier →ₗ[ℝ] E)
    (I : E →L[ℝ] H¹(V))
    (hi : ∀ φ : SmoothTest D.carrier, I (e φ) = testRestriction D V hV φ)
    (φ : SmoothTest D.carrier) :
    cutoffReadoutH1 D V hV ψ hψ I (e φ) =
      testFunctionToH1 (cutoffPhysicalTest D ψ φ) := by
  apply WkpSpaceOn.ext_of_base_ae D.carrier.isOpen
  have hb := cutoffReadoutH1_base D V hV ψ hψ I (e φ)
  have ht := testRestrictionFun_base D V φ
  rw [hi] at hb
  have htv : ∀ᵐ x ∂(volume : Measure (Space (m+1))), x ∈ V →
      wkpBaseCoordinateCLM (testRestriction D V hV φ) x = φ x := by
    exact (ae_restrict_iff' hV.measurableSet).mp ht
  have htΩ := htv.filter_mono
    (MeasureTheory.ae_mono (Measure.restrict_le_self :
      SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))) ≤ volume))
  have hproduct := mkWkpSpaceOnOfContDiff_apply_ae
    (n := m+1) (k := 1) (p := (2 : ENNReal))
    (Ω := (D.carrier : Set (Space (m+1))))
    (cutoffPhysicalTest D ψ φ).1.toFun
    (cutoffPhysicalTest D ψ φ).1.contDiff
    (cutoffPhysicalTest D ψ φ).1.hasCompactSupport (baseIndex (m+1) 1)
  filter_upwards [hb,htΩ,hproduct] with x hx hφx hp
  have hp2 : wkpBaseCoordinateCLM (testFunctionToH1 (cutoffPhysicalTest D ψ φ)) x =
      ψ.toFun x * φ x := by
    simpa only [wkpBaseCoordinateCLM_apply,testFunctionToH1,
      baseIndex_toList,PDE.iteratedPartialDeriv,cutoffPhysicalTest] using hp
  change wkpBaseCoordinateCLM (cutoffReadoutH1 D V hV ψ hψ I (e φ)) x =
    wkpBaseCoordinateCLM (testFunctionToH1 (cutoffPhysicalTest D ψ φ)) x
  rw [hx,hp2]
  change ψ.toFun x * wkpBaseCoordinateCLM (testRestriction D V hV φ) x =
    ψ.toFun x * φ x
  by_cases hxV : x ∈ V
  · rw [hφx hxV]
  · have hzero : ψ.toFun x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hs => hxV (hψ hs))
    rw [hzero,zero_mul,zero_mul]

/-- Genuine zero boundary membership follows by dense actual tests and H10 closedness. -/
theorem cutoffReadoutH1_mem_H10
    (D : SmoothBoundedDomain (m+1)) (V : Set (Space (m+1))) (hV : IsOpen V)
    (ψ : Friedrichs.NativeTest (m+1)) (hψ : tsupport ψ.toFun ⊆ V)
    (e : SmoothTest D.carrier →ₗ[ℝ] E) (he : DenseRange e)
    (I : E →L[ℝ] H¹(V))
    (hi : ∀ φ : SmoothTest D.carrier, I (e φ) = testRestriction D V hV φ)
    (z : E) :
    cutoffReadoutH1 D V hV ψ hψ I z ∈
      (h10SubmoduleOn (n := m+1) (Ω := (D.carrier : Set (Space (m+1))))) := by
  let T := cutoffReadoutH1 D V hV ψ hψ I
  have hclosed : IsClosed {z : E | T z ∈
      (h10SubmoduleOn (n := m+1) (Ω := (D.carrier : Set (Space (m+1)))))} :=
    (h10SubmoduleOn (n := m+1) (Ω := (D.carrier : Set (Space (m+1))))).isClosed.preimage
      T.continuous
  have hrange : Set.range e ⊆ {z : E | T z ∈
      (h10SubmoduleOn (n := m+1) (Ω := (D.carrier : Set (Space (m+1)))))} := by
    rintro z ⟨φ,rfl⟩
    change cutoffReadoutH1 D V hV ψ hψ I (e φ) ∈
      (h10SubmoduleOn (n := m+1) (Ω := (D.carrier : Set (Space (m+1)))))
    rw [cutoffReadoutH1_on_test D V hV ψ hψ e I hi φ]
    exact (testFunctionToH10 (cutoffPhysicalTest D ψ φ)).property
  exact closure_minimal hrange hclosed (by rw [he.closure_range]; exact mem_univ z)

end WeightedCalderon.SuperquadraticSource
end
