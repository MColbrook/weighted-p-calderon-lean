module
public import CollarKernelClassicalExtension
public import C1SmoothMatrixFlux

/-! Finite-order actual ambient representatives of EVERY state in the
proved coherent Morrey image, not just Riesz columns. True derivative
words give actual scalar derivatives by continuous evaluation; compact
closure gives uniform continuity of all finite jets, and the pinned
geometric extension theorem constructs the C^(k+1) representative. This
is not one bulk infinity extension or a supplied regularity certificate.
New Codex AI assembly, adapting the accepted
kernel-column proof and attributed PDEAtlas/Mathlib extension/calculus. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.SobolevLift
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology Distributions Gradient
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {Ω : Set (Space (m+1))} [Boundary.C1ExtensionAtlas (m+1) Ω]
local instance : Fact (0 < m+1) := ⟨by omega⟩
local instance : Fact (1 ≤ ENNReal.ofReal (((2*(m+1) : ℕ) : ℝ))) := ⟨by
  apply ENNReal.one_le_ofReal.mpr
  exact_mod_cast (show 1 ≤ 2*(m+1) by omega)⟩
local notation "σ" => (((2*(m+1) : ℕ) : ℝ))
local notation "hmor" => WeightedCalderon.SuperquadraticSource.collarSource_dimension_lt_double (m+1) (by omega)
local notation "hconj" => WeightedCalderon.SuperquadraticSource.collarSource_double_holderConjugate (m+1) (by omega)

 theorem morreyImage_partialDeriv_word
    (hΩ : IsOpen Ω) (A : (j : ℕ) → E →L[ℝ] W^{j+1,ENNReal.ofReal σ}(Ω))
    (hA : ∀ j k z,baseRepresentative (A j z)
      =ᵐ[SobolevSpace.domainMeasure (m+1) Ω] baseRepresentative (A k z))
    (z : E) (α : List (Fin (m+1))) (i : Fin (m+1)) {x : Space (m+1)} (hx : x∈Ω) :
    PDE.partialDeriv i (fun t => morreyOperatorWord hmor hconj A α t z) x=
      morreyOperatorWord hmor hconj A (α++[i]) x z := by
  have hw := morreyOperatorWord_hasFDerivAt hΩ hmor hconj A hA α hx
  have hd : HasFDerivAt (fun t => morreyOperatorWord hmor hconj A α t z)
      ((ContinuousLinearMap.apply ℝ ℝ z).comp (morreyOperatorWordDerivative hmor hconj A α x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ z).hasFDerivAt.comp x hw
  rw [PDE.partialDeriv,hd.fderiv]
  simp [morreyOperatorWordDerivative,PiLp.single_apply]

 theorem morreyImage_iteratedPartial_eq_reverse
    (hΩ : IsOpen Ω) (A : (j : ℕ) → E →L[ℝ] W^{j+1,ENNReal.ofReal σ}(Ω))
    (hA : ∀ j k z,baseRepresentative (A j z)
      =ᵐ[SobolevSpace.domainMeasure (m+1) Ω] baseRepresentative (A k z))
    (z : E) (α : List (Fin (m+1))) :
    EqOn (PDE.iteratedPartialDeriv α (fun t => morreyOperatorWord hmor hconj A [] t z))
      (fun t => morreyOperatorWord hmor hconj A α.reverse t z) Ω := by
  induction α with
  | nil => exact fun x hx => rfl
  | cons i α ih =>
    intro x hx
    have heq : PDE.iteratedPartialDeriv α (fun t => morreyOperatorWord hmor hconj A [] t z)
        =ᶠ[𝓝 x] fun t => morreyOperatorWord hmor hconj A α.reverse t z :=
      (show ∀ᶠ t in 𝓝 x,t∈Ω from hΩ.mem_nhds hx).mono (fun t ht => ih ht)
    change (fderiv ℝ (PDE.iteratedPartialDeriv α
      (fun t => morreyOperatorWord hmor hconj A [] t z)) x) (EuclideanSpace.single i (1 : ℝ))=_
    rw [heq.fderiv_eq]
    exact (morreyImage_partialDeriv_word hΩ A hA z α.reverse i hx).trans
      (by simp only [List.reverse_cons])

 theorem morreyImage_contDiffUpToBoundary
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (A : (j : ℕ) → E →L[ℝ] W^{j+1,ENNReal.ofReal σ}(Ω))
    (hA : ∀ j k z,baseRepresentative (A j z)
      =ᵐ[SobolevSpace.domainMeasure (m+1) Ω] baseRepresentative (A k z))
    (z : E) (k : ℕ) : ContDiffUpToBoundary k (fun x => morreyOperatorWord hmor hconj A [] x z) Ω := by
  have hc : ContDiffOn ℝ ∞ (fun x => morreyOperatorWord hmor hconj A [] x z) (closure Ω) :=
    (morreyOperatorWord_contDiffOn_closure hΩ hmor hconj A hA []).clm_apply contDiffOn_const
  refine ⟨(hc.of_le (by simp)).mono subset_closure,?_⟩
  intro α hα
  have hcα : Continuous (fun x => morreyOperatorWord hmor hconj A α.reverse x z) :=
    (morreyOperatorWord_continuous hmor hconj A α.reverse).clm_apply continuous_const
  have hu := hΩb.isCompact_closure.uniformContinuousOn_of_continuous hcα.continuousOn
  exact (hu.mono subset_closure).congr
    (fun x hx => (morreyImage_iteratedPartial_eq_reverse hΩ A hA z α hx).symm)

 theorem morreyImage_exists_finite_ambient_extension
    (D : SmoothBoundedDomain (m+1))
    (A : (j : ℕ) → E →L[ℝ] W^{j+1,ENNReal.ofReal σ}((D.carrier : Set (Space (m+1)))))
    (hA : ∀ j k z,baseRepresentative (A j z)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] baseRepresentative (A k z))
    (z : E) (k : ℕ) :
    letI := D.geometricAtlas
    ∃ g : Space (m+1) → ℝ,ContDiff ℝ (k+1) g ∧ HasCompactSupport g ∧
      EqOn g (fun x => morreyOperatorWord hmor hconj A [] x z) (closure (D.carrier : Set (Space (m+1)))) := by
  letI := D.geometricAtlas
  obtain ⟨g,hg,hgc,hgf⟩ :=
    (morreyImage_contDiffUpToBoundary D.carrier.isOpen D.bounded A hA z (k+1)).exists_contDiff_succ_extension
      k D.carrier.isOpen D.bounded
        (WeightedCalderon.ConductivityMetric.source_domain_all_order_graph_boundary D (k+1))
  refine ⟨g,hg,hgc,?_⟩
  have hc : Continuous (fun x => morreyOperatorWord hmor hconj A [] x z) :=
    (morreyOperatorWord_continuous hmor hconj A []).clm_apply continuous_const
  exact fun x hx => closure_minimal (fun t ht => hgf ht) (isClosed_eq hg.continuous hc) hx

 theorem morreyImage_extension_partial_eq_on_closure
    (hΩ : IsOpen Ω) (A : (j : ℕ) → E →L[ℝ] W^{j+1,ENNReal.ofReal σ}(Ω))
    (hA : ∀ j k z,baseRepresentative (A j z)
      =ᵐ[SobolevSpace.domainMeasure (m+1) Ω] baseRepresentative (A k z))
    (z : E) (g : Space (m+1) → ℝ) (hg : ContDiff ℝ 2 g)
    (hgz : EqOn g (fun x => morreyOperatorWord hmor hconj A [] x z) (closure Ω))
    (i : Fin (m+1)) (x : Space (m+1)) (hx : x∈closure Ω) :
    PDE.partialDeriv i g x=morreyOperatorWord hmor hconj A [i] x z := by
  have hpart : Continuous (PDE.partialDeriv i g) := by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      (PDE.Analysis.contDiff_gradient_of_contDiff_two hg).continuous
    change Continuous (fun t => gradient g t i) at h
    simpa only [PDE.gradient_apply_eq_partialDeriv] using h
  have hword : Continuous (fun t => morreyOperatorWord hmor hconj A [i] t z) :=
    (morreyOperatorWord_continuous hmor hconj A [i]).clm_apply continuous_const
  apply closure_minimal (s := Ω) (t := {t | PDE.partialDeriv i g t=morreyOperatorWord hmor hconj A [i] t z})
    ?_ (isClosed_eq hpart hword) hx
  intro t ht
  have he : g =ᶠ[𝓝 t] fun w => morreyOperatorWord hmor hconj A [] w z :=
    (show ∀ᶠ w in 𝓝 t,w∈Ω from hΩ.mem_nhds ht).mono (fun w hw => hgz (subset_closure hw))
  change (fderiv ℝ g t) (EuclideanSpace.single i (1 : ℝ))=_
  rw [he.fderiv_eq]
  exact morreyImage_partialDeriv_word hΩ A hA z [] i ht

end WeightedCalderon.GreenSource
