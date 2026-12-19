module

public import ActualReferenceWindowGeometry

/-! Genuine source-window levels below any positive ceiling. Existing
endpoint bounds restrict to the smaller interval and its cotangent
difference allowance increases. No desired regularity or numerical
window bound is assumed. Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric PDE.Elliptic.Regularity.Quasilinear
open scoped ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_normal_reference_window_geometry_below {m : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1))) (EuclideanSpace ℝ (Fin (m+1))))
    (hE : ContDiff ℝ ∞ (fun x => E x)) (hEi : ContDiff ℝ ∞ (fun y => E.symm y))
    (K : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K) (hKt : K ⊆ E.target)
    (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hf : ContDiff ℝ ∞ f) (B0 τ : ℝ) (hτ : 0<τ) :
    ∃ Cg c D0 Cwin : ℝ,0 < Cg ∧ 0 < c ∧ 0 < D0 ∧ D0≤τ ∧ 0 < Cwin ∧ Cg*D0 ≤ 1/2 ∧
      ∀ P ∈ K,‖chartGradientMap E P‖ ≤ Cg ∧
      c ≤ ‖chartGradientMap E P (EuclideanSpace.single (Fin.last m) 1)‖ ∧
      ∀ μ δ R : ℝ,0 < μ → μ ≤ B0 → 0 ≤ δ → δ ≤ 1 → 0 < R → R ≤ 1 →
      R ≤ δ*μ/Cwin →
      ‖smoothTangentDatumField f (Fin.last m) P‖ ≤ δ*μ/(4*Cg) →
      ∀ x ∈ K,dist x P ≤ R →
      ∀ lo k : ℝ,0 ≤ lo → lo ≤ k → k ≤ D0*μ →
        ‖chartGradientMap E x‖ ≤ Cg ∧
        ‖smoothTangentDatumField f (Fin.last m) x‖ ≤ δ*μ/(2*Cg) ∧
        ‖chartGradientMap E x-chartGradientMap E P‖ ≤ δ/(2*D0) ∧
        ‖chartGradientMap E x (smoothTangentDatumField f (Fin.last m) x+
          lo • EuclideanSpace.single (Fin.last m) 1)‖ ≤ μ ∧
        ‖chartGradientMap E x (smoothTangentDatumField f (Fin.last m) x+
          k • EuclideanSpace.single (Fin.last m) 1)‖ ≤ μ := by
  obtain ⟨Cg,c,D0,Cwin,hCg,hc,hD0,hCwin,hCD,hWindow⟩ :=
    exists_actual_normal_reference_window_geometry E hE hEi K hK hKt f hf B0
  let D : ℝ := min D0 τ
  have hD : 0<D := lt_min hD0 hτ
  have hDD0 : D≤D0 := min_le_left _ _
  have hDτ : D≤τ := min_le_right _ _
  have hCD' : Cg*D≤1/2 :=
    (mul_le_mul_of_nonneg_left hDD0 hCg.le).trans hCD
  refine ⟨Cg,c,D,Cwin,hCg,hc,hD,hDτ,hCwin,hCD',?_⟩
  intro P hP
  obtain ⟨hMP,hNormal,hWin⟩ := hWindow P hP
  refine ⟨hMP,hNormal,?_⟩
  intro μ δ R hμ hμB hδ hδ1 hR hR1 hRadius hCenter x hxK hxR lo k hlo hlok hkD
  have hkD0 : k≤D0*μ :=
    hkD.trans (mul_le_mul_of_nonneg_right hDD0 hμ.le)
  have hw := hWin μ δ R hμ hμB hδ hδ1 hR hR1 hRadius hCenter
    x hxK hxR lo k hlo hlok hkD0
  have hDen : δ/(2*D0)≤δ/(2*D) :=
    div_le_div_of_nonneg_left hδ (by positivity) (by linarith only [hDD0])
  exact ⟨hw.1,hw.2.1,hw.2.2.1.trans hDen,hw.2.2.2⟩

end WeightedCalderon.CriticalRegularity
