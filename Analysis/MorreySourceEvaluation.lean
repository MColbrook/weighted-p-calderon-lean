module

public import PDE.Spaces.Sobolev.Inequalities.Morrey.HigherOrder.Embedding
public import PDE.Spaces.Holder.On
public import PDE.Spaces.Sobolev.Calculus.Slicing.HigherOrder

/-! Actual point and derivative functionals, including boundary points, of a
bounded supercritical Sobolev source operator. The genuine Morrey extension,
weak derivative word map and bounded Holder point evaluator construct every
functional and one norm cap before all source labels AND all ambient points.
No point-evaluation or derivative estimate is supplied as a certificate.
Reuse: PDEAtlas Team Apache-2.0, immutable
5667695a5658fd715b2b0066e961f33fe056b258, Morrey HigherOrder.Embedding,
FiniteExponent.Embedding and Holder.On. New assembly:
Codex AI. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace WeightedCalderon.SobolevLift

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n r : ℕ} [Fact (0 < n)]
variable {Ω : Set (EuclideanSpace ℝ (Fin n))} {p q : ℝ}
variable [Fact (1 ≤ ENNReal.ofReal p)] [Boundary.C1ExtensionAtlas n Ω]

def morreySourceDerivativeOperator (hp : (n : ℝ) < p) (hpq : p.HolderConjugate q)
    (α : List (Fin n)) (hα : α.length + 1 ≤ r)
    (L : E →L[ℝ] W^{r,ENNReal.ofReal p}(Ω)) :
    E →L[ℝ] HolderSpace.C0GammaOn (EuclideanSpace ℝ (Fin n))
      (finiteMorreyHolderExponent n p Fact.out hp) :=
  (SobolevSpace.finiteMorreyEmbedding Fact.out hp hpq).comp
    ((Extension.C1.extensionCLM (n := n) (p := ENNReal.ofReal p) (Ω := Ω)).comp
      ((derivativeWordCLM (n := n) (m := r) (r := 1) (p := ENNReal.ofReal p)
        (Ω := Ω) α hα).comp L))

theorem morreySourceDerivativeOperator_apply
    (hp : (n : ℝ) < p) (hpq : p.HolderConjugate q)
    (α : List (Fin n)) (hα : α.length + 1 ≤ r)
    (L : E →L[ℝ] W^{r,ENNReal.ofReal p}(Ω)) (f : E)
    (x : EuclideanSpace ℝ (Fin n)) :
    morreySourceDerivativeOperator hp hpq α hα L f x =
      finiteMorreyDerivativeRepresentativeOn hp hpq α hα (L f) x :=
  rfl

def morreySourceDerivativeEvaluation
    (hp : (n : ℝ) < p) (hpq : p.HolderConjugate q)
    (α : List (Fin n)) (hα : α.length + 1 ≤ r)
    (L : E →L[ℝ] W^{r,ENNReal.ofReal p}(Ω))
    (x : EuclideanSpace ℝ (Fin n)) : E →L[ℝ] ℝ :=
  (HolderSpace.C0GammaOn.evalCLM x).comp
    (morreySourceDerivativeOperator hp hpq α hα L)

theorem morreySourceDerivativeEvaluation_apply
    (hp : (n : ℝ) < p) (hpq : p.HolderConjugate q)
    (α : List (Fin n)) (hα : α.length + 1 ≤ r)
    (L : E →L[ℝ] W^{r,ENNReal.ofReal p}(Ω))
    (x : EuclideanSpace ℝ (Fin n)) (f : E) :
    morreySourceDerivativeEvaluation hp hpq α hα L x f =
      finiteMorreyDerivativeRepresentativeOn hp hpq α hα (L f) x :=
  rfl

theorem morreySourceDerivative_norm_le
    (hp : (n : ℝ) < p) (hpq : p.HolderConjugate q)
    (α : List (Fin n)) (hα : α.length + 1 ≤ r)
    (L : E →L[ℝ] W^{r,ENNReal.ofReal p}(Ω)) (f : E)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖finiteMorreyDerivativeRepresentativeOn hp hpq α hα (L f) x‖ ≤
      ‖morreySourceDerivativeOperator hp hpq α hα L‖ * ‖f‖ := by
  exact ((morreySourceDerivativeOperator hp hpq α hα L f).norm_apply_le x).trans
    ((morreySourceDerivativeOperator hp hpq α hα L).le_opNorm f)

theorem morreySourceDerivativeEvaluation_opNorm_le
    (hp : (n : ℝ) < p) (hpq : p.HolderConjugate q)
    (α : List (Fin n)) (hα : α.length + 1 ≤ r)
    (L : E →L[ℝ] W^{r,ENNReal.ofReal p}(Ω))
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖morreySourceDerivativeEvaluation hp hpq α hα L x‖ ≤
      ‖morreySourceDerivativeOperator hp hpq α hα L‖ := by
  exact ContinuousLinearMap.opNorm_le_bound _
    (norm_nonneg _) (fun f => morreySourceDerivative_norm_le hp hpq α hα L f x)

theorem morreySourceDerivative_contDiffOn_closure
    (hp : (n : ℝ) < p) (hpq : p.HolderConjugate q)
    (α : List (Fin n)) (k : ℕ) (hα : α.length + k + 1 ≤ r)
    (L : E →L[ℝ] W^{r,ENNReal.ofReal p}(Ω)) (f : E) :
    ContDiffOn ℝ k
      (morreySourceDerivativeOperator hp hpq α (by omega) L f) (closure Ω) := by
  exact finiteMorreyDerivativeRepresentativeOn_contDiffOn_closure
    hp hpq k α hα (L f)

theorem morreySourceBase_ae
    (hp : (n : ℝ) < p) (hpq : p.HolderConjugate q) (hr : 1 ≤ r)
    (L : E →L[ℝ] W^{r,ENNReal.ofReal p}(Ω)) (f : E) :
    (fun x => morreySourceDerivativeOperator hp hpq [] (by simpa using hr) L f x)
      =ᵐ[domainMeasure n Ω] baseRepresentative (L f) := by
  have hidx : derivativeWordIndex (n := n) (m := r) (r := 1)
      [] (by simpa using hr) (baseIndex n 1) = baseIndex n r := by
    rw [derivativeWordIndex_baseIndex]
    rfl
  have h := finiteMorreyDerivativeRepresentativeOn_ae
    hp hpq [] (by simpa using hr) (L f)
  change finiteMorreyDerivativeRepresentativeOn hp hpq [] (by simpa using hr) (L f)
    =ᵐ[domainMeasure n Ω]
      (fun x => (((L f : WkpAmbientOn n r (ENNReal.ofReal p) Ω)
        (baseIndex n r) : DerivLp n (ENNReal.ofReal p) Ω) :
          EuclideanSpace ℝ (Fin n) → ℝ) x)
  simpa only [hidx] using h

end WeightedCalderon.SobolevLift
end
