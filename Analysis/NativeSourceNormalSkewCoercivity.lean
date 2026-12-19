module
public import NativeSourceComponentCoercivity
public import NormalSkewMatrix

/-! Exact native skew cancellation preserves actual positive-strip coercivity.
No reference annulus or small tangent datum is needed for the quadratic
form: the reference correction is literally skew. The source tensor
coercivity is already proved for the actual attained positive component.
Author: Codex AI; reuse attributed actual component
coercivity and finite real skew algebra, not a new coefficient assumption. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity PDE.Analysis
open PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal Sobolev ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option backward.isDefEq.respectTransparency false

theorem native_normal_skew_coefficient_quadratic_ae {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A B : Fin n → Fin n → DerivLp n ∞ Ω) (l : Fin n) :
    ∀ᵐ x ∂domainMeasure n Ω,∀ ξ : Fin n → ℝ,
      (∑ i,∑ j,nativeNormalSkewCoefficient A B l i j x*ξ j*ξ i)=
        ∑ i,∑ j,A i j x*ξ j*ξ i := by
  have hskew := ae_all_iff.mpr (fun i : Fin n => ae_all_iff.mpr
    (fun j : Fin n => nativeNormalSkewCoefficient_apply_ae A B l i j))
  filter_upwards [hskew] with x hx ξ
  have he : (fun i j => nativeNormalSkewCoefficient A B l i j x)=
      normalSkewAdjustedMatrix (fun i j => A i j x) (fun i => B i l x) l := by
    funext i j
    rw [hx i j]
  change (∑ i,∑ j,(fun a b => nativeNormalSkewCoefficient A B l a b x) i j*ξ j*ξ i)=_
  rw [he]
  exact normalSkewAdjustedMatrix_quadratic _ _ _ _

theorem exists_actual_source_native_normal_strip_skew_coercivity {m : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1))) (EuclideanSpace ℝ (Fin (m+1))))
    (hE : ContDiff ℝ 1 (fun x => E x)) (hEi : ContDiff ℝ 1 (fun y => E.symm y))
    (K : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K) (hKt : K ⊆ E.target)
    (b : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hb : Continuous b) (hbc : HasCompactSupport b)
    (p B0 a : ℝ) (hp : 1 < p) (ha : 0 < a) :
    ∃ α : ℝ,0 < α ∧
      ∀ μ ε L : ℝ,0 < μ → μ ≤ B0 → 0 < ε → 1 ≤ L →
      ∀ (θ η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
        (W H : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)))
        (J : EuclideanSpace ℝ (Fin (m+1))×EuclideanSpace ℝ (Fin (m+1)) →
          EuclideanSpace ℝ (Fin (m+1)))
        (CJ : ℝ≥0) (Q S : Fin (m+1) → WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
        (A B : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
        (GQ GS : Fin (m+1) → Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1))),
      NativeFullNormalSystemOn E p ε L b K θ W H J CJ Q S A B GQ GS →
      ∀ l : Fin (m+1),∀ lo k : ℝ,a*μ ≤ lo →
      let D : Opens (EuclideanSpace ℝ (Fin (m+1))) :=
        ⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩
      let P := nativeH1GradientField D (W+H)
      let N := partialDerivCLM l (W+H);
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),η.toFun x ≠ 0 →
        x ∈ K ∧ ‖chartGradientMap E x (P.val (baseIndex (m+1) 1) x)‖ ≤ μ) →
      let σ : ℝ := (ε+μ^2)^((p-2)/2);
      ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),η.toFun x ≠ 0 →
        lo ≤ wkpBaseCoordinateCLM N x ∧ wkpBaseCoordinateCLM N x < k →
        ∀ ξ : Fin (m+1) → ℝ,(α*σ)*(∑ i,(ξ i)^2) ≤
          ∑ i,∑ j,nativeNormalSkewCoefficient A B l i j x*ξ j*ξ i := by
  obtain ⟨α,hα,hCoerce⟩ := exists_actual_source_native_component_strip_coercivity
    E hE hEi K hK hKt b hb hbc p B0 a hp ha
  refine ⟨α,hα,?_⟩
  intro μ ε L hμ hμB hε hL θ η W H J CJ Q S A B GQ GS hsys l lo k hlo
    D P N hupper σ
  have hc := hCoerce μ ε L hμ hμB hε hL θ η W H J CJ Q S A B GQ GS hsys
    l lo k hlo hupper
  filter_upwards [hc,native_normal_skew_coefficient_quadratic_ae A B l] with x hx he
  intro hηx hstrip ξ
  rw [he ξ]
  exact hx hηx hstrip ξ

end WeightedCalderon.CriticalRegularity
