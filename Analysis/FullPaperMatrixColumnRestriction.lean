module
public import FullPaperLinearizedKernelPropertiesSourceBridge
public import UniformTestForcing
/-! Genuine compact forcing support restricts a column law to a smaller
regular open set. Arbitrary coefficient values outside it are retained. -/
@[expose] public noncomputable section
namespace PalomarPaper
open WeightedCalderon Set Filter MeasureTheory SobolevSpace.GraphSpace
open WeightedCalderon.GreenSource
open scoped ENNReal InnerProductSpace Sobolev ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem linearized_column_equation_restrict {m : ℕ}
    (Omega V : TopologicalSpace.Opens (Space (m+1)))
    (hVO : (V : Set (Space (m+1))) ⊆ Omega) (p : ℝ)
    (gamma : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hgamma : ContDiffOn ℝ ∞ gamma (V : Set (Space (m+1))))
    (ha : ContDiffOn ℝ ∞ a (V : Set (Space (m+1))))
    (hne : ∀ x∈(V : Set (Space (m+1))),a x≠0)
    (G : Space (m+1) × Space (m+1) → ℝ)
    (y : Space (m+1))
    (hColumns : ∀ phi : TestFunctionOn (m+1) (V : Set (Space (m+1))),
        Integrable (fun x => G (x,y) *
          (-∑ i : Fin (m+1),PDE.partialDeriv i
            (fun z => WeightedCalderon.fluxDerivative p (gamma z) (a z)
              (gradient phi.1.toFun z) i) x)) (domainMeasure Omega) ∧
        (∫ x,G (x,y) *
          (-∑ i : Fin (m+1),PDE.partialDeriv i
            (fun z => WeightedCalderon.fluxDerivative p (gamma z) (a z)
              (gradient phi.1.toFun z) i) x) ∂domainMeasure Omega)=phi.1.toFun y)
    (phi : TestFunctionOn (m+1) (V : Set (Space (m+1)))) :
    Integrable (fun x => G (x,y) *
      (-∑ i : Fin (m+1),PDE.partialDeriv i
        (fun z => WeightedCalderon.fluxDerivative p (gamma z) (a z)
          (gradient phi.1.toFun z) i) x)) (domainMeasure V) ∧
    (∫ x,G (x,y) *
      (-∑ i : Fin (m+1),PDE.partialDeriv i
        (fun z => WeightedCalderon.fluxDerivative p (gamma z) (a z)
          (gradient phi.1.toFun z) i) x) ∂domainMeasure V)=phi.1.toFun y := by
  let f := uniformTestForcing (V : Set (Space (m+1))) V.isOpen
    p gamma a hgamma ha hne phi
  have hForce : (fun x => -∑ i : Fin (m+1),PDE.partialDeriv i
      (fun z => WeightedCalderon.fluxDerivative p (gamma z) (a z)
        (gradient phi.1.toFun z) i) x)=f.toFun := by
    funext x
    exact (uniformTestForcing_apply (V : Set (Space (m+1))) V.isOpen
      p gamma a hgamma ha hne phi x).symm
  have hForcePoint := fun x => congrFun hForce x
  have hC : Integrable (fun x => G (x,y)*f x) (domainMeasure Omega) ∧
      (∫ x,G (x,y)*f x ∂domainMeasure Omega)=phi.1.toFun y := by
    simpa only [hForcePoint] using! hColumns phi
  have hV : (∫ x,G (x,y)*f x ∂domainMeasure V)=∫ x,G (x,y)*f x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun hs => hx (f.tsupport_subset hs)),mul_zero]
  have hO : (∫ x,G (x,y)*f x ∂domainMeasure Omega)=∫ x,G (x,y)*f x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport
      (fun hs => hx (hVO (f.tsupport_subset hs))),mul_zero]
  have hResult : Integrable (fun x => G (x,y)*f x) (domainMeasure V) ∧
      (∫ x,G (x,y)*f x ∂domainMeasure V)=phi.1.toFun y :=
    ⟨hC.1.mono_measure (Measure.restrict_mono hVO le_rfl),
      hV.trans (hO.symm.trans hC.2)⟩
  simpa only [hForcePoint] using! hResult

end PalomarPaper
end
