module
public import HolderOperatorEvaluation
public import OperatorWeakDerivative
public import MorreySourceCoherence
public import PDE.Spaces.Sobolev.Boundary.Regularity.Closure
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! True OPERATOR-NORM smooth derivative-word evaluations on the physical
closure, for an actual coherent family of bounded all-order Sobolev maps.
The source space may be infinite-dimensional. Genuine Morrey Holder
control first proves strong continuity; the proved weak-to-strong
Frechet lemma supplies the interior derivative. Actual C1 atlas geometry
extends that derivative within the closure, then a word induction proves
all finite orders. No separate-smoothness shortcut or boundary-evaluation
certificate is used. PDEAtlas/Mathlib and prior attributed AI Morrey
proofs are reused. New assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.SobolevLift
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.GreenSource
open scoped ENNReal Sobolev ContDiff Topology NNReal InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))} {p q : ℝ}
variable [Fact (1 ≤ ENNReal.ofReal p)] [Boundary.C1ExtensionAtlas (m+1) Ω]
local instance : Fact (0 < m+1) := ⟨by omega⟩
local instance wordDualNormedAddCommGroup : NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance wordDualNormedSpace : NormedSpace ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance wordDerivativeNormedAddCommGroup :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin (m+1)) →L[ℝ] (E →L[ℝ] ℝ)) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance wordDerivativeNormedSpace :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin (m+1)) →L[ℝ] (E →L[ℝ] ℝ)) :=
  ContinuousLinearMap.toNormedSpace

 def morreyOperatorWord (hp : ((m+1 : ℕ) : ℝ) < p) (hpq : p.HolderConjugate q)
    (A : (j : ℕ) → E →L[ℝ] W^{j+1,ENNReal.ofReal p}(Ω))
    (α : List (Fin (m+1))) (x : EuclideanSpace ℝ (Fin (m+1))) : E →L[ℝ] ℝ :=
  morreySourceDerivativeEvaluation hp hpq α (le_refl _) (A α.length) x

 def morreyOperatorWordDerivative (hp : ((m+1 : ℕ) : ℝ) < p) (hpq : p.HolderConjugate q)
    (A : (j : ℕ) → E →L[ℝ] W^{j+1,ENNReal.ofReal p}(Ω))
    (α : List (Fin (m+1))) (x : EuclideanSpace ℝ (Fin (m+1))) :
    EuclideanSpace ℝ (Fin (m+1)) →L[ℝ] (E →L[ℝ] ℝ) :=
  ∑ i : Fin (m+1),(EuclideanSpace.proj i).smulRight
    (morreyOperatorWord hp hpq A (α++[i]) x)

 theorem morreyOperatorWord_continuous
    (hp : ((m+1 : ℕ) : ℝ) < p) (hpq : p.HolderConjugate q)
    (A : (j : ℕ) → E →L[ℝ] W^{j+1,ENNReal.ofReal p}(Ω)) (α : List (Fin (m+1))) :
    Continuous (morreyOperatorWord hp hpq A α) :=
  holderImageEvaluation_continuous (morreySourceDerivativeOperator hp hpq α (le_refl _) (A α.length))

 theorem morreyOperatorWordDerivative_continuous
    (hp : ((m+1 : ℕ) : ℝ) < p) (hpq : p.HolderConjugate q)
    (A : (j : ℕ) → E →L[ℝ] W^{j+1,ENNReal.ofReal p}(Ω)) (α : List (Fin (m+1))) :
    Continuous (morreyOperatorWordDerivative hp hpq A α) := by
  apply continuous_finsetSum
  intro i hi
  exact ((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin (m+1)))
    (E →L[ℝ] ℝ) (EuclideanSpace.proj i)).continuous).comp
      (morreyOperatorWord_continuous hp hpq A (α++[i]))

 theorem morreyOperatorWord_hasFDerivAt
    (hΩ : IsOpen Ω) (hp : ((m+1 : ℕ) : ℝ) < p) (hpq : p.HolderConjugate q)
    (A : (j : ℕ) → E →L[ℝ] W^{j+1,ENNReal.ofReal p}(Ω))
    (hA : ∀ j k v,baseRepresentative (A j v)
      =ᵐ[SobolevSpace.domainMeasure (m+1) Ω] baseRepresentative (A k v))
    (α : List (Fin (m+1))) {x : EuclideanSpace ℝ (Fin (m+1))} (hx : x ∈ Ω) :
    HasFDerivAt (morreyOperatorWord hp hpq A α)
      (morreyOperatorWordDerivative hp hpq A α x) x := by
  apply hasFDerivAt_operator_of_scalar_derivatives Ω hΩ
    (morreyOperatorWord hp hpq A α) (morreyOperatorWordDerivative hp hpq A α) ?_ hx
    (morreyOperatorWordDerivative_continuous hp hpq A α).continuousAt
  intro y hy v
  let U := A (α.length+1) v
  have heq : (fun t => morreyOperatorWord hp hpq A α t v) =ᶠ[𝓝 y]
      finiteMorreyDerivativeRepresentativeOn hp hpq α (by omega) U := by
    filter_upwards [hΩ.mem_nhds hy] with t ht
    exact finiteMorreyDerivativeRepresentativeOn_eqOn_closure_of_base_ae hΩ hp hpq hp hpq
      (A α.length v) U (hA α.length (α.length+1) v) α (le_refl _) (by omega) (subset_closure ht)
  have hs := finiteMorreyDerivativeRepresentativeOn_hasFDerivAt hp hpq α (by omega) U hy
  have hd : (morreyOperatorWordDerivative hp hpq A α y).flip v =
      innerSL ℝ (WithLp.toLp 2 fun i : Fin (m+1) =>
        finiteMorreyDerivativeRepresentativeOn hp hpq (α++[i]) (by simp) U y) := by
    ext w
    simp only [morreyOperatorWordDerivative,ContinuousLinearMap.flip_apply,
      sum_apply,ContinuousLinearMap.smulRight_apply,
      smul_apply,smul_eq_mul,
      morreyOperatorWord,morreySourceDerivativeEvaluation_apply]
    simp [U,innerSL_apply_apply,PiLp.inner_apply,Real.inner_apply,mul_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply congrArg (fun t : ℝ => w i*t)
    exact finiteMorreyDerivativeRepresentativeOn_eqOn_closure_of_base_ae
      hΩ hp hpq hp hpq (A (α++[i]).length v) (A (α.length+1) v)
      (hA (α++[i]).length (α.length+1) v) (α++[i]) (le_refl _) (by simp) (subset_closure hy)
  rw [hd]
  exact hs.congr_of_eventuallyEq heq

 theorem morreyOperatorWord_hasFDerivWithinAt_closure
    (hΩ : IsOpen Ω) (hp : ((m+1 : ℕ) : ℝ) < p) (hpq : p.HolderConjugate q)
    (A : (j : ℕ) → E →L[ℝ] W^{j+1,ENNReal.ofReal p}(Ω))
    (hA : ∀ j k v,baseRepresentative (A j v)
      =ᵐ[SobolevSpace.domainMeasure (m+1) Ω] baseRepresentative (A k v))
    (α : List (Fin (m+1))) {x : EuclideanSpace ℝ (Fin (m+1))} (hx : x ∈ closure Ω) :
    HasFDerivWithinAt (morreyOperatorWord hp hpq A α)
      (morreyOperatorWordDerivative hp hpq A α x) (closure Ω) x :=
  Boundary.Regularity.hasFDerivWithinAt_closure_of_continuous_derivative
    (morreyOperatorWord_continuous hp hpq A α)
    (morreyOperatorWordDerivative_continuous hp hpq A α)
    (fun y hy => morreyOperatorWord_hasFDerivAt hΩ hp hpq A hA α hy) hx

 theorem morreyOperatorWord_contDiffOn_closure
    (hΩ : IsOpen Ω) (hp : ((m+1 : ℕ) : ℝ) < p) (hpq : p.HolderConjugate q)
    (A : (j : ℕ) → E →L[ℝ] W^{j+1,ENNReal.ofReal p}(Ω))
    (hA : ∀ j k v,baseRepresentative (A j v)
      =ᵐ[SobolevSpace.domainMeasure (m+1) Ω] baseRepresentative (A k v))
    (α : List (Fin (m+1))) :
    ContDiffOn ℝ ∞ (morreyOperatorWord hp hpq A α) (closure Ω) := by
  apply contDiffOn_infty.mpr
  suffices ∀ k : ℕ,∀ α : List (Fin (m+1)),
      ContDiffOn ℝ k (morreyOperatorWord hp hpq A α) (closure Ω) by exact fun k => this k α
  intro k
  induction k with
  | zero =>
    intro α
    rw [Nat.cast_zero,contDiffOn_zero]
    exact (morreyOperatorWord_continuous hp hpq A α).continuousOn
  | succ k ih =>
    intro α
    have hd : ContDiffOn ℝ k (morreyOperatorWordDerivative hp hpq A α) (closure Ω) := by
      apply ContDiffOn.sum
      intro i hi
      exact contDiffOn_const.smulRight (ih (α++[i]))
    refine (contDiffOn_succ_iff_hasFDerivWithinAt (n := k) (by simp)).2 ?_
    intro x hx
    refine ⟨closure Ω,?_,by simp,morreyOperatorWordDerivative hp hpq A α,?_,hd⟩
    · simpa [insert_eq_of_mem hx] using (self_mem_nhdsWithin : closure Ω ∈ 𝓝[closure Ω] x)
    · intro y hy
      exact morreyOperatorWord_hasFDerivWithinAt_closure hΩ hp hpq A hA α hy

end WeightedCalderon.SobolevLift
