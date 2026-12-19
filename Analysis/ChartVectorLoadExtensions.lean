module

public import ChartFluxExtension

/-!
# Constructed target L2 flux and vector load with their true Piola equation

Both target fields are constructed from genuine physical L2 classes.
The literal transformed representative identities and every chart-cutoff
H10 equation are conclusions. No transformed field or transported weak
PDE is supplied. Author: Codex AI; reuse the attributed
actual Piola flux extension and genuine linear weak-flux chart transfer.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.WeakChangeOfVariables
open scoped ENNReal NNReal RealInnerProductSpace Sobolev ContDiff Distributions

set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false

 theorem exists_actual_chart_vector_divergence_extensions {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : SobolevSpace.Boundary.C1ExtensionAtlas n Ω) (a : Fin A.N)
    (he : ContDiff ℝ ∞ (A.chart a)) (hei : ContDiff ℝ ∞ (A.chart a).symm)
    (q f : Fin n → DerivLp n 2 Ω)
    (hweak : ∀ v : H10SpaceOn n Ω,
      (∑ i,⟪q i,derivCoordCLM i v⟫)= -(∑ i,⟪f i,derivCoordCLM i v⟫))
    (χ θ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤)
    (hχ : tsupport χ.toFun ⊆ (A.chart a).target)
    (hθ : ∀ y ∈ tsupport χ.toFun,θ.toFun y=1) :
    ∃ Q F : Fin n → DerivLp n 2 (HalfSpace.upper n),
      (∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),y ∈ tsupport χ.toFun →∀ i,
        Q i y=(piolaTransform (A.chart a) (fun x => WithLp.toLp 2 (fun j => q j x)) y) i) ∧
      (∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),y ∈ tsupport χ.toFun →∀ i,
        F i y=(piolaTransform (A.chart a) (fun x => WithLp.toLp 2 (fun j => f j x)) y) i) ∧
      ∀ v : H10SpaceOn n (HalfSpace.upper n),
        (∑ i,⟪Q i,derivCoordCLM i (cutoffH10 (HalfSpace.isOpen_upper n) χ v)⟫)=
          -(∑ i,⟪F i,derivCoordCLM i (cutoffH10 (HalfSpace.isOpen_upper n) χ v)⟫) := by
  obtain ⟨Q,hQ⟩ := exists_actual_chartFlux_extension A a he hei θ q
  obtain ⟨F,hF⟩ := exists_actual_chartFlux_extension A a he hei θ f
  have hQa : ∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),y ∈ tsupport χ.toFun →∀ i,
      Q i y=(piolaTransform (A.chart a) (fun x => WithLp.toLp 2 (fun j => q j x)) y) i := by
    filter_upwards [hQ] with y hy hys
    exact hy (hχ hys) (hθ y hys)
  have hFa : ∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),y ∈ tsupport χ.toFun →∀ i,
      F i y=(piolaTransform (A.chart a) (fun x => WithLp.toLp 2 (fun j => f j x)) y) i := by
    filter_upwards [hF] with y hy hys
    exact hy (hχ hys) (hθ y hys)
  exact ⟨Q,F,hQa,hFa,actual_chart_vector_divergence_cutoff_identity A a q f hweak χ hχ Q F hQa hFa⟩

end WeightedCalderon.CriticalRegularity
