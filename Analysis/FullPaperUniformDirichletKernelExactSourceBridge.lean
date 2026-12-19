module
public import FullPaperUniformMatrixSourceBridge
public import UniformGreenRepresentation
public import UniformGreenLocallyIntegrable
public import FullPaperLinearizedKernelPropertiesSourceBridge
/-! Exact-witness companion of the checked uniform Dirichlet factory.
The SAME actual uniformGreenKernel is exposed for smooth comparison.
A genuine Dirichlet inverse kernel on any bounded open set.
The actual uniform DJ inverse constructs the kernel. Full rough H01
uniqueness, compact-source representation, every column law and BOTH
joint LF laws are proved. No smooth-boundary, atlas, kernel, source
solution or ellipticity certificate is assumed. Dimension two remains.
Codex AI; attributed uniform-source/kernel and Mathlib Fubini,
distribution and PDEAtlas weak-graph proofs are reused. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon Set Filter MeasureTheory SobolevSpace.GraphSpace
open WeightedCalderon.GreenSource
open scoped ENNReal InnerProductSpace Sobolev ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem uniformGreenKernel_isDirichletMatrixKernel {m : ℕ}
    (Omega : TopologicalSpace.Opens (Space (m+1))) (_hn : 2 ≤ m+1)
    (hOmega : Bornology.IsBounded (Omega : Set (Space (m+1))))
    (p c C delta N : ℝ) (hp : 1 < p)
    (hc : 0 < c) (hC : 0 ≤ C) (hdelta : 0 < delta) (hN : 0 < N)
    (gamma : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hgamma : ContDiffOn ℝ (⊤ : ℕ∞) gamma (Omega : Set (Space (m+1))))
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a (Omega : Set (Space (m+1))))
    (hLo : ∀ x∈Omega,c ≤ gamma x) (hHi : ∀ x∈Omega,gamma x ≤ C)
    (haLo : ∀ x∈Omega,delta ≤ ‖a x‖) (haHi : ∀ x∈Omega,‖a x‖ ≤ N) :
    IsDirichletMatrixKernel Omega (linearizedConductivity p gamma a)
      (uniformGreenKernel Omega hOmega p c C delta N hp hc hC hdelta hN
        gamma a hgamma ha hLo hHi haLo haHi) := by
  let G := uniformGreenKernel Omega hOmega p c C delta N hp hc hC hdelta hN
    gamma a hgamma ha hLo hHi haLo haHi
  have hne : ∀ x∈(Omega : Set (Space (m+1))),a x≠0 :=
    fun x hx => norm_pos_iff.mp (lt_of_lt_of_le hdelta (haLo x hx))
  have hJoint : LocallyIntegrableOn G
      ((Omega : Set (Space (m+1))) ×ˢ (Omega : Set (Space (m+1)))) volume :=
    uniformGreenKernel_locallyIntegrable_joint Omega hOmega p c C delta N
      hp hc hC hdelta hN gamma a hgamma ha hLo hHi haLo haHi
  have hSym : ∀ x y,G (x,y)=G (y,x) :=
    uniformGreenKernel_symmetric Omega hOmega p c C delta N hp hc hC hdelta hN
      gamma a hgamma ha hLo hHi haLo haHi
  have hColumns := uniformGreenKernel_point_source_columns Omega hOmega
    p c C delta N hp hc hC hdelta hN gamma a hgamma ha hLo hHi haLo haHi
  change IsDirichletMatrixKernel Omega (linearizedConductivity p gamma a) G
  refine ⟨?_,?_⟩
  · exact matrixKernelProperties_of_linearized_columns Omega p gamma a hgamma ha hne G
      (uniformGreenKernel_smooth Omega hOmega p c C delta N
        hp hc hC hdelta hN gamma a hgamma ha hLo hHi haLo haHi)
      hJoint hSym
      (uniformGreenKernel_locallyIntegrable_columns Omega hOmega
        p c C delta N hp hc hC hdelta hN gamma a hgamma ha hLo hHi haLo haHi)
      hColumns
  · intro phi
    let F := compactTestSource Omega hOmega phi
    have hF : (F : Space (m+1) → ℝ) =ᵐ[domainMeasure Omega] phi.toFun :=
      compactTestSource_ae Omega hOmega phi
    let S := uniformDJSource (Omega : Set (Space (m+1))) (Nat.succ_pos m)
      Omega.isOpen hOmega p c C delta N hp hc hC hdelta hN
      gamma a hgamma ha hLo hHi haLo haHi
    let U : H01 Omega := ofNativeH01 (S F)
    have hWeak : IsMatrixWeakSolution Omega (linearizedConductivity p gamma a)
        phi.toFun (h01Base U) (h01Gradient U) := by
      apply (isMatrixWeakSolution_linearized_iff_native Omega p gamma a phi F hF U).mpr
      intro W
      have hW := uniformDJSource_weak (Omega : Set (Space (m+1))) (Nat.succ_pos m)
        Omega.isOpen hOmega p c C delta N hp hc hC hdelta hN
        gamma a hgamma ha hLo hHi haLo haHi F W
      rw [toNative_ofNative_H01]
      exact ⟨hW.1,(Lp.memLp F).integrable_mul
        (Lp.memLp (wkpBaseCoordinateCLM W.val)),hW.2⟩
    refine ⟨U,hWeak,?_,?_⟩
    · intro V hV
      have hVN := (isMatrixWeakSolution_linearized_iff_native
        Omega p gamma a phi F hF V).mp hV
      have he : toNativeH01 V=S F :=
        uniformDJSource_unique (Omega : Set (Space (m+1))) (Nat.succ_pos m)
          Omega.isOpen hOmega p c C delta N hp hc hC hdelta hN
          gamma a hgamma ha hLo hHi haLo haHi F (toNativeH01 V)
          (fun W => (hVN W).2.2)
      simpa only [ofNative_toNative_H01] using!
        congrArg (fun W => ofNativeH01 W) he
    · have hReading := uniformSmoothSourceReading_ae Omega hOmega
        p c C delta N hp hc hC hdelta hN gamma a hgamma ha hLo hHi haLo haHi phi
      filter_upwards [hReading,ae_restrict_mem Omega.isOpen.measurableSet] with x hx hxO
      have hPoint := uniformGreenKernel_smooth_source_representation Omega hOmega
        p c C delta N hp hc hC hdelta hN gamma a hgamma ha hLo hHi haLo haHi x hxO phi
      refine ⟨hPoint.1,?_⟩
      rw [h01Base_eq_native,toNative_ofNative_H01]
      exact hx.symm.trans hPoint.2.symm

end PalomarPaper
end
