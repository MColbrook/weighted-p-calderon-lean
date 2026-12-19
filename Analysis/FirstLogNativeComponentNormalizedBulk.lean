module

public import FirstLogCappedChartNormalizedBulkBounds
public import SourceAllGradientRows

/-! First-log uniform adaptation (Codex AI) of the attributed
literal source Q and EVERY spatial-load column inherit one uniform budget.
Exact attributed proof reuse: NativeNormalizedNormalBulk and the actual raw
Piola/spatial derivative estimate. The free coordinate is retained.
The constant precedes all caps, states, windows AND differentiation directions.
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open PDE.Analysis.Operator PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal Sobolev ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option backward.isDefEq.respectTransparency false

theorem exists_first_log_uniform_native_component_normalized_bulk_bounds {m : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1))) (EuclideanSpace ℝ (Fin (m+1))))
    (hE : ContDiff ℝ 2 (fun x => E x)) (hEi : ContDiff ℝ 2 (fun y => E.symm y))
    (K : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K) (hKt : K ⊆ E.target)
    (J0 J1 : ℝ) (hJ1 : 0≤J1)
    (p B0 : ℝ) (hp : 1 < p) :
    ∃ C : ℝ,0 < C ∧
      ∀ (b : EuclideanSpace ℝ (Fin (m+1)) → ℝ),ContDiff ℝ ∞ b →
      ∀ μ ε L : ℝ,0 < μ → μ ≤ B0 → 0 < ε → 1 ≤ L →
      ∀ (θ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤)
        (W H : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)))
        (J : EuclideanSpace ℝ (Fin (m+1))×EuclideanSpace ℝ (Fin (m+1)) → EuclideanSpace ℝ (Fin (m+1)))
        (CJ : ℝ≥0) (Q S : Fin (m+1) → WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
        (A B : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
        (GQ GS : Fin (m+1) → Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1))),
      NativeFullNormalSystemOn E p ε L b K θ W H J CJ Q S A B GQ GS →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ K →
        |b (E.symm x)|≤J0 ∧ ‖gradient b (E.symm x)‖≤J1) →

      ∀ l : Fin (m+1),∀ O : Set (EuclideanSpace ℝ (Fin (m+1))),O ⊆ K →
      let D : Opens (EuclideanSpace ℝ (Fin (m+1))) := ⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩
      let P := nativeH1GradientField D (W+H);
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ O →
        ‖chartGradientMap E x (P.val (baseIndex (m+1) 1) x)‖ ≤ μ) →
      ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ O →
        ∀ i : Fin (m+1),|wkpBaseCoordinateCLM (Q i) x| ≤
          C*((ε+μ^2)^((p-2)/2))*μ ∧
          |GQ i l x| ≤ C*((ε+μ^2)^((p-2)/2))*μ := by
  letI : Fact (0 < m+1) := ⟨by omega⟩
  obtain ⟨C,hC,hRaw⟩ := exists_first_log_uniform_capped_chart_normalized_bulk_bounds
    E hE hEi K hK hKt J0 J1 hJ1 p B0 hp
  refine ⟨C,hC,?_⟩
  intro b hb μ ε L hμ hμB hε hL θ W H J CJ Q S A B GQ GS hsys hlog l O hOK D P hcap
  obtain ⟨_hJ,_hJc,_hLip,_hJ0,_hrows,_hglobal,htrue,_hLaw⟩ := hsys
  filter_upwards [htrue,hcap,hlog] with x ht hc hlogx hx
  rcases ht (hOK hx) with ⟨hQ,_hS,_hA,_hB,hGQ,_hGS⟩
  have hr := hRaw b hb μ ε L hμ hμB hε hL x (hOK hx) (hlogx (hOK hx)).1 (hlogx (hOK hx)).2 (P.val (baseIndex (m+1) 1) x) (hc hx)
  intro i
  constructor
  · rw [hQ i]
    exact hr.1 i
  · rw [hGQ i l,← Real.norm_eq_abs]
    have hh := hr.2 (EuclideanSpace.single l 1)
    simp only [EuclideanSpace.single,PiLp.norm_single,norm_one,mul_one] at hh
    exact (PiLp.norm_apply_le _ i).trans hh

end WeightedCalderon.CriticalRegularity
