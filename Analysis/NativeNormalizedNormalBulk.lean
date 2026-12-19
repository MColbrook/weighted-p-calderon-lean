module

public import CappedChartNormalizedBulkBounds
public import SourceFullNormalRows

/-! Literal source-native Q and GQ inherit ONE actual all-state bulk budget.
The numerical C is constructed from the raw source before every original
cap, amplitude, native state, system and measured window. The actual
source representatives identify SAME Q/GQ with the genuine Piola flux
and spatial derivative; actual physical upper amplitude alone suffices.
No positive annulus, flux/load estimate or derivative certificate is
assumed. This discharges the bulk coefficient caps used in finite-set
pairings; no boundary regularity is inferred.
Codex AI; attributed actual source/raw capped calculus.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open PDE.Analysis.Operator PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal Sobolev ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_native_normalized_bulk_bounds {m : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1))) (EuclideanSpace ℝ (Fin (m+1))))
    (hE : ContDiff ℝ 2 (fun x => E x)) (hEi : ContDiff ℝ 2 (fun y => E.symm y))
    (K : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K) (hKt : K ⊆ E.target)
    (b : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hb : ContDiff ℝ ∞ b)
    (p B0 : ℝ) (hp : 1 < p) :
    ∃ C : ℝ,0 < C ∧ ∀ μ ε L : ℝ,0 < μ → μ ≤ B0 → 0 < ε → 1 ≤ L →
      ∀ (θ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤)
        (W H : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)))
        (J : EuclideanSpace ℝ (Fin (m+1))×EuclideanSpace ℝ (Fin (m+1)) → EuclideanSpace ℝ (Fin (m+1)))
        (CJ : ℝ≥0) (Q S : Fin (m+1) → WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
        (A B : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
        (GQ GS : Fin (m+1) → Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1))),
      NativeFullNormalSystemOn E p ε L b K θ W H J CJ Q S A B GQ GS →
      ∀ O : Set (EuclideanSpace ℝ (Fin (m+1))),O ⊆ K →
      let D : Opens (EuclideanSpace ℝ (Fin (m+1))) := ⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩
      let P := nativeH1GradientField D (W+H);
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ O →
        ‖chartGradientMap E x (P.val (baseIndex (m+1) 1) x)‖ ≤ μ) →
      ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ O →
        ∀ i : Fin (m+1),|wkpBaseCoordinateCLM (Q i) x| ≤
          C*((ε+μ^2)^((p-2)/2))*μ ∧
          |GQ i (Fin.last m) x| ≤ C*((ε+μ^2)^((p-2)/2))*μ := by
  letI : Fact (0 < m+1) := ⟨by omega⟩
  obtain ⟨C,hC,hRaw⟩ := exists_actual_capped_chart_normalized_bulk_bounds
    E hE hEi K hK hKt b hb p B0 hp
  refine ⟨C,hC,?_⟩
  intro μ ε L hμ hμB hε hL θ W H J CJ Q S A B GQ GS hsys O hOK D P hcap
  obtain ⟨_hJ,_hJc,_hLip,_hJ0,_hrows,_hglobal,htrue,_hLaw⟩ := hsys
  filter_upwards [htrue,hcap] with x ht hc hx
  rcases ht (hOK hx) with ⟨hQ,_hS,_hA,_hB,hGQ,_hGS⟩
  have hr := hRaw μ ε L hμ hμB hε hL x (hOK hx) (P.val (baseIndex (m+1) 1) x) (hc hx)
  intro i
  constructor
  · rw [hQ i]
    exact hr.1 i
  · rw [hGQ i (Fin.last m),← Real.norm_eq_abs]
    have hh := hr.2 (EuclideanSpace.single (Fin.last m) 1)
    simp only [EuclideanSpace.single,PiLp.norm_single,norm_one,mul_one] at hh
    exact (PiLp.norm_apply_le _ i).trans hh

end WeightedCalderon.CriticalRegularity
