module

public import ReferenceEndpointUpper
public import ChartCotangentCompactBudget
public import ChartGradientRange
public import NativeSmoothTangentDatum

/-! Actual local source-window geometry from smooth fields and a true small datum.
Compact inverse-chart and C1 field budgets CONSTRUCT Cg,c,D0,Cwin before
every center, amplitude and radius. The genuine scalar radius condition
R<=delta*mu/Cwin and actual center datum smallness then DERIVE the full
datum/cotangent/endpoint bounds on the window. No numerical field norm,
Lipschitz modulus, inverse floor or endpoint/annulus certificate is supplied.
Center normal alignment remains a separate actual geometric construction.
Codex AI; attribution in actual inverse/compact field imports.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric PDE.Elliptic.Regularity.Quasilinear
open scoped ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 22000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_normal_reference_window_geometry {m : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1))) (EuclideanSpace ℝ (Fin (m+1))))
    (hE : ContDiff ℝ ∞ (fun x => E x)) (hEi : ContDiff ℝ ∞ (fun y => E.symm y))
    (K : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K) (hKt : K ⊆ E.target)
    (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hf : ContDiff ℝ ∞ f) (B0 : ℝ) :
    ∃ Cg c D0 Cwin : ℝ,0 < Cg ∧ 0 < c ∧ 0 < D0 ∧ 0 < Cwin ∧ Cg*D0 ≤ 1/2 ∧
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
  obtain ⟨Cg,hCg,hCot⟩ := exists_actual_chart_cotangent_uniform_compact_budget
    E (hE.of_le (by simp)) (hEi.of_le (by simp)) K hK
  let r := smoothTangentDatumField f (Fin.last m)
  have hr : ContDiff ℝ 1 r := (smoothTangentDatumField_contDiff f hf (Fin.last m)).of_le (by simp)
  obtain ⟨Cr,hCr,hDatum⟩ := exists_uniform_C1_field_budget_near_compact r hr K hK
  obtain ⟨B,hB,hRange⟩ := exists_actual_compact_chart_gradient_range
    E (hE.of_le (by simp)) (hEi.of_le (by simp)) K hK hKt
  let D0 := 1/(2*Cg)
  let Cwin := 1+4*Cg*Cr+max B0 1
  have hD0 : 0 < D0 := by dsimp only [D0];positivity
  have hCwin : 0 < Cwin := by dsimp only [Cwin];positivity
  have hCD : Cg*D0=1/2 := by dsimp only [D0];field_simp <;> ring
  have hWin4 : 4*Cg*Cr ≤ Cwin := by
    have hh : 0 ≤ max B0 1 := le_trans zero_le_one (le_max_right _ _)
    dsimp only [Cwin]
    linarith only [hh]
  have hWinB : max B0 1 ≤ Cwin := by
    have hh : 0 ≤ 4*Cg*Cr := by positivity
    dsimp only [Cwin]
    linarith only [hh]
  refine ⟨Cg,1/B,D0,Cwin,hCg,one_div_pos.mpr hB,hD0,hCwin,hCD.le,?_⟩
  intro P hPK
  have hMP : ‖chartGradientMap E P‖ ≤ Cg := by
    simpa only [chartGradientMap,chartCotangentMap] using (hCot P hPK P (by simp)).1
  have hc : 1/B ≤ ‖chartGradientMap E P (EuclideanSpace.single (Fin.last m) 1)‖ := by
    have hh := hRange P hPK (EuclideanSpace.single (Fin.last m) 1)
    simp only [EuclideanSpace.single,PiLp.norm_single,norm_one] at hh
    exact (div_le_iff₀ hB).2 (by nlinarith only [hh])
  refine ⟨hMP,hc,?_⟩
  intro μ δ R hμ hμB hδ hδ1 hR hR1 hRadius hCenter x hxK hxR lo k hlo hlok hkD
  have hμWin : μ ≤ Cwin := hμB.trans ((le_max_left B0 1).trans hWinB)
  have hRδ : R ≤ δ := hRadius.trans ((div_le_iff₀ hCwin).2 (by
    nlinarith only [mul_le_mul_of_nonneg_left hμWin hδ]))
  have hRadiusMul : R*Cwin ≤ δ*μ := (le_div_iff₀ hCwin).mp hRadius
  have hCrR : Cr*R ≤ δ*μ/(4*Cg) := by
    apply (le_div_iff₀ (by positivity : 0 < 4*Cg)).2
    have hh := mul_le_mul_of_nonneg_left hWin4 hR.le
    nlinarith only [hh,hRadiusMul]
  obtain ⟨hMx,hMdiff⟩ := hCot P hPK x (hxR.trans hR1)
  have hM : ‖chartGradientMap E x‖ ≤ Cg := by
    simpa only [chartGradientMap,chartCotangentMap] using hMx
  have hdiff : ‖chartGradientMap E x-chartGradientMap E P‖ ≤ δ/(2*D0) := by
    calc
      _ ≤ Cg*dist x P := by
        simpa only [chartGradientMap,chartCotangentMap] using hMdiff
      _ ≤ Cg*R := mul_le_mul_of_nonneg_left hxR hCg.le
      _ ≤ Cg*δ := mul_le_mul_of_nonneg_left hRδ hCg.le
      _ = _ := by dsimp only [D0];field_simp <;> ring
  have hdatum : ‖r x‖ ≤ δ*μ/(2*Cg) := by
    have hdiffR := (hDatum P hPK x (hxR.trans hR1)).2
    calc
      _ = ‖(r x-r P)+r P‖ := by congr 1;module
      _ ≤ ‖r x-r P‖+‖r P‖ := norm_add_le _ _
      _ ≤ Cr*dist x P+δ*μ/(4*Cg) := add_le_add hdiffR hCenter
      _ ≤ Cr*R+δ*μ/(4*Cg) :=
        by linarith only [mul_le_mul_of_nonneg_left hxR hCr.le]
      _ ≤ δ*μ/(4*Cg)+δ*μ/(4*Cg) := by linarith only [hCrR]
      _ = _ := by ring
  have hEnd := reference_strip_endpoint_upper_bounds (chartGradientMap E x) (r x)
    (Fin.last m) Cg D0 μ δ lo k hCg hD0.le hμ.le hδ1 hCD.le hM hdatum hlo hlok hkD
  exact ⟨hM,hdatum,hdiff,hEnd.1,hEnd.2⟩

end WeightedCalderon.CriticalRegularity
