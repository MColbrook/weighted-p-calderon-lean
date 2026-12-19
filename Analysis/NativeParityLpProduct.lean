module
public import NativeEvenReflectionCalculus
public import PDE.Elliptic.Variational.DivergenceForm
import Mathlib.Tactic

/-! Actual even/odd Lp reflection and multiplication.
The product law is equality of true L2 classes, with an L-infinity coefficient.
Its proof transports actual AE product representatives using the genuine pinned
reflection change of variables. No pointwise AE-composition certificate is
assumed. PDEAtlas Team Apache-2.0 and Mathlib Lp calculus reused; Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def nativeParityExtend {n : ℕ} [Fact (0 < n)]
    {p : ENNReal} [Fact (1 ≤ p)] (b : Bool) :
    DerivLp n p (HalfSpace.upper n) →L[ℝ] DerivLp n p Set.univ :=
  if b then HalfSpace.evenExtendLp (n := n) (p := p)
  else HalfSpace.oddExtendLp (n := n) (p := p)

theorem nativeParityExtend_piecewise_of_ae_eq {n : ℕ} [Fact (0 < n)]
    {p : ENNReal} [Fact (1 ≤ p)] (b : Bool)
    (u : DerivLp n p (HalfSpace.upper n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : (u : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n (HalfSpace.upper n)] f) :
    (nativeParityExtend b u : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume] fun x => if x ∈ HalfSpace.upper n then f x
        else if b then f (HalfSpace.reflect n x) else -f (HalfSpace.reflect n x) := by
  cases b
  · have h := (HalfSpace.oddExtendLp_apply_ae_piecewise_of_ae_eq (n := n) (p := p) u f hf).trans
      (native_halfspace_piecewise_swap_ae _ _)
    simpa [nativeParityExtend] using h
  · have h := (HalfSpace.evenExtendLp_apply_ae_piecewise_of_ae_eq (n := n) (p := p) u f hf).trans
      (native_halfspace_piecewise_swap_ae _ _)
    simpa [nativeParityExtend] using h

theorem nativeParityExtend_lp_product {n : ℕ} [Fact (0 < n)] (b c : Bool)
    (a : DerivLp n ∞ (HalfSpace.upper n))
    (u : DerivLp n 2 (HalfSpace.upper n)) :
    nativeParityExtend (b == c) (a • u) =
      (nativeParityExtend b a) • (nativeParityExtend c u) := by
  have hp : ((a • u : DerivLp n 2 (HalfSpace.upper n)) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n (HalfSpace.upper n)] fun x => a x * u x :=
    mulLpLeft_apply_ae (n := n) (p := (2 : ENNReal)) (Ω := HalfSpace.upper n) a u
  have he := nativeParityExtend_piecewise_of_ae_eq (b == c) (a • u) _ hp
  have ha := nativeParityExtend_piecewise_of_ae_eq b a _ Filter.EventuallyEq.rfl
  have hu := nativeParityExtend_piecewise_of_ae_eq c u _ Filter.EventuallyEq.rfl
  have hg := mulLpLeft_apply_ae (n := n) (p := (2 : ENNReal)) (Ω := Set.univ)
    (nativeParityExtend b a) (nativeParityExtend c u)
  apply Lp.ext
  simp only [domainMeasure, Measure.restrict_univ] at hg ⊢
  change (((nativeParityExtend b a) • (nativeParityExtend c u) :
    DerivLp n 2 Set.univ) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
      (fun x => nativeParityExtend b a x * nativeParityExtend c u x) at hg
  filter_upwards [he, ha, hu, hg] with x heq haq huq hgq
  rw [heq, hgq, haq, huq]
  cases b <;> cases c <;> by_cases hx : x ∈ HalfSpace.upper n <;> simp [hx] <;> ring

end WeightedCalderon.CriticalRegularity
