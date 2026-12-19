module

public import LargeDatumPhysicalReferenceAnnulus
public import NativeChartPhysicalAmplitude

/-! A genuine large-datum annulus for EVERY bounded normal reference parameter.
The smooth datum jets and actual compact inverse chart give pointwise bounds;
the source wrapper derives its center upper budget from the actual H2 trace.
The reference is not the unknown full gradient. Both signs of the normal
parameter are allowed. Author: Codex AI.
Reuse: attributed smooth datum/trace and compact chart geometry in imports. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.Trace.HalfSpace
open PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal Sobolev ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_large_datum_all_parameter_reference_annulus {m : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1))) (EuclideanSpace ℝ (Fin (m+1))))
    (hE : ContDiff ℝ 1 (fun x => E x)) (hEi : ContDiff ℝ 1 (fun y => E.symm y))
    (K : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K) (hKt : K ⊆ E.target)
    (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hf : ContDiff ℝ ∞ f)
    (a Dnormal : ℝ) (ha : 0 < a) (hDn : 0 ≤ Dnormal) :
    ∃ κ D Cscale : ℝ,0 < κ ∧ κ ≤ D ∧ 1 ≤ D ∧ 0 < Cscale ∧
      ∀ μ : ℝ,0 < μ →
      ∀ (P : EuclideanSpace ℝ (Fin (m+1))) (R0 : ℝ),
      P ∈ K → ball P R0 ⊆ K → 0 < R0 → R0 ≤ 1 → Cscale*R0 ≤ μ →
      (∀ i : Fin (m+1),i ≠ Fin.last m → |PDE.partialDeriv i f P| ≤ μ) →
      a*μ ≤ ‖smoothTangentDatumField f (Fin.last m) P‖ →
      ∀ x ∈ ball P R0,∀ t : ℝ,|t| ≤ Dnormal*μ →
        κ*μ ≤ ‖chartGradientMap E x
          (smoothTangentDatumField f (Fin.last m) x+t • EuclideanSpace.single (Fin.last m) 1)‖ ∧
        ‖chartGradientMap E x
          (smoothTangentDatumField f (Fin.last m) x+t • EuclideanSpace.single (Fin.last m) 1)‖ ≤ D*μ := by
  classical
  obtain ⟨Cf,hCf,hDiff⟩ := exists_actual_smooth_datum_component_difference_budget f hf K hK
  obtain ⟨BR,D0,hBR,hD0,hGeom⟩ :=
    exists_actual_compact_chart_gradient_two_sided E hE hEi K hK hKt
  have hBRp : 0 < BR := zero_lt_one.trans_le hBR
  let s : ℝ := Real.sqrt ((m+1 : ℕ) : ℝ)
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  let κ0 : ℝ := a/(4*s)
  have hκ0 : 0 < κ0 := by dsimp only [κ0];positivity
  let Cscale : ℝ := Cf+Cf/κ0+1
  have hCs : 0 < Cscale := by dsimp only [Cscale];positivity
  let κ : ℝ := min (κ0/BR) 1
  let D : ℝ := max 1 (D0*(s*(2+Dnormal)))
  have hκ : 0 < κ := lt_min (div_pos hκ0 hBRp) zero_lt_one
  have hD : 1 ≤ D := le_max_left _ _
  refine ⟨κ,D,Cscale,hκ,(min_le_right _ _).trans hD,hD,hCs,?_⟩
  intro μ hμ P R0 hPK hBall hR hR1 hscale hCenter hLarge x hx t ht
  have hxK : x ∈ K := hBall hx
  have hCfC : Cf ≤ Cscale := by
    have hh : 0 ≤ Cf/κ0 := by positivity
    dsimp only [Cscale]
    linarith only [hh]
  have hDivC : Cf/κ0 ≤ Cscale := by dsimp only [Cscale];linarith only [hCf]
  have hCR : Cf*R0 ≤ μ :=
    (mul_le_mul_of_nonneg_right hCfC hR.le).trans hscale
  have hCRκ : Cf*R0 ≤ κ0*μ := by
    have hh := (mul_le_mul_of_nonneg_right hDivC hR.le).trans hscale
    have he : Cf/κ0*R0=(Cf*R0)/κ0 := by ring
    rw [he] at hh
    nlinarith only [(div_le_iff₀ hκ0).mp hh]
  have hOneLarge : ∃ j : Fin (m+1),
      2*κ0*μ < |smoothTangentDatumField f (Fin.last m) P j| := by
    by_contra h
    have hh : ∀ j,|smoothTangentDatumField f (Fin.last m) P j| ≤ 2*κ0*μ :=
      fun j => le_of_not_gt (fun hj => h ⟨j,hj⟩)
    have hnorm := euclidean_norm_le_sqrt_card_of_component_bound
      (smoothTangentDatumField f (Fin.last m) P) (2*κ0*μ) (by positivity) hh
    have he : Real.sqrt ((m+1 : ℕ) : ℝ)*(2*κ0*μ)=a*μ/2 := by
      dsimp only [κ0,s]
      field_simp [hs.ne'] <;> ring
    rw [he] at hnorm
    nlinarith only [hLarge,hnorm,mul_pos ha hμ]
  obtain ⟨j,hj⟩ := hOneLarge
  have hjn : j ≠ Fin.last m := by
    intro he
    subst j
    simp only [smoothTangentDatumField,PiLp.toLp_apply,ite_true,abs_zero] at hj
    have hh : 0 < 2*κ0*μ := by positivity
    linarith only [hj,hh]
  have hjLarge : 2*κ0*μ < |PDE.partialDeriv j f P| := by
    simpa only [smoothTangentDatumField,PiLp.toLp_apply,if_neg hjn] using hj
  have hxR : dist x P ≤ R0 := (mem_ball.mp hx).le
  have hd (i : Fin (m+1)) : |PDE.partialDeriv i f x-PDE.partialDeriv i f P| ≤ Cf*R0 :=
    (hDiff P hPK i x (hxR.trans hR1)).trans
      (mul_le_mul_of_nonneg_left hxR hCf.le)
  let Qx := smoothTangentDatumField f (Fin.last m) x+
    t • EuclideanSpace.single (Fin.last m) 1
  have hRow (i : Fin (m+1)) :
      Qx i=if i=Fin.last m then t else PDE.partialDeriv i f x := by
    dsimp only [Qx,smoothTangentDatumField]
    by_cases hi : i=Fin.last m
    · subst i;simp
    · simp [hi,Ne.symm hi]
  have hLower : κ0*μ ≤ |Qx j| := by
    rw [hRow j,if_neg hjn]
    have hh : |PDE.partialDeriv j f P| ≤ Cf*R0+|PDE.partialDeriv j f x| := by
      calc
        _ = |(PDE.partialDeriv j f P-PDE.partialDeriv j f x)+PDE.partialDeriv j f x| := by congr 1;ring
        _ ≤ |PDE.partialDeriv j f P-PDE.partialDeriv j f x|+|PDE.partialDeriv j f x| := abs_add_le _ _
        _ ≤ _ := by
          have hdj := hd j
          rw [abs_sub_comm] at hdj
          linarith only [hdj]
    linarith only [hjLarge,hCRκ,hh]
  have hcoord : ∀ i : Fin (m+1),|Qx i| ≤ (2+Dnormal)*μ := by
    intro i
    rw [hRow i]
    by_cases hi : i=Fin.last m
    · rw [if_pos hi]
      nlinarith only [ht,hμ]
    · rw [if_neg hi]
      have hTwo : |PDE.partialDeriv i f x| ≤ 2*μ := by
        calc
          _ = |(PDE.partialDeriv i f x-PDE.partialDeriv i f P)+PDE.partialDeriv i f P| := by congr 1;ring
          _ ≤ |PDE.partialDeriv i f x-PDE.partialDeriv i f P|+|PDE.partialDeriv i f P| := abs_add_le _ _
          _ ≤ Cf*R0+μ := add_le_add (hd i) (hCenter i hi)
          _ ≤ _ := by linarith only [hCR]
      nlinarith only [hTwo,mul_nonneg hDn hμ.le]
  have hNorm := euclidean_norm_le_sqrt_card_of_component_bound Qx ((2+Dnormal)*μ) (by positivity) hcoord
  have hComp : |Qx j| ≤ ‖Qx‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le Qx j
  have hLo0 : (κ0/BR)*μ ≤ ‖chartGradientMap E x Qx‖ := by
    have hMul := hLower.trans (hComp.trans (hGeom x hxK Qx).1)
    have hh : (κ0*μ)/BR ≤ ‖chartGradientMap E x Qx‖ :=
      (div_le_iff₀ hBRp).mpr (by nlinarith only [hMul])
    convert! hh using 1 <;> ring
  constructor
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hμ.le).trans hLo0
  · calc
      _ ≤ D0*‖Qx‖ := (hGeom x hxK Qx).2
      _ ≤ D0*(Real.sqrt ((m+1 : ℕ) : ℝ)*((2+Dnormal)*μ)) :=
        mul_le_mul_of_nonneg_left hNorm (zero_le_one.trans hD0)
      _ = (D0*(s*(2+Dnormal)))*μ := by dsimp only [s];ring
      _ ≤ D*μ := mul_le_mul_of_nonneg_right (le_max_right _ _) hμ.le

end WeightedCalderon.CriticalRegularity
