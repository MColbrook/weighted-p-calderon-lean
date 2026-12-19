module

public import LargeDatumReferenceRange
public import CompactChartGeometry
public import ChartGradientRange

/-! The ACTUAL large-datum native reference has a physical annulus.
The compact inverse chart constructs the norm conversion; the genuine
trace-to-center/datum budget constructs the coordinate reference range.
No physical reference annulus, numerical chart norm or gradient continuity
is a premise. This concerns the REFERENCE field, not the unknown full
gradient. Codex AI, reusing attributed native
normal-reference, exact trace comparison and compact inverse geometry. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace
open PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal Sobolev ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_large_datum_native_reference_physical_annulus
    {m : ℕ} [Fact (0 < m+1)]
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1))) (EuclideanSpace ℝ (Fin (m+1))))
    (hE : ContDiff ℝ 1 (fun x => E x)) (hEi : ContDiff ℝ 1 (fun y => E.symm y))
    (K : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K) (hKt : K⊆E.target)
    (f : EuclideanSpace ℝ (Fin (m+1))→ℝ) (hf : ContDiff ℝ ∞ f)
    (a : ℝ) (ha : 0<a) :
    ∃ kappa D Cscale : ℝ,0<kappa ∧ 1≤D ∧ kappa≤D ∧ 0<Cscale ∧
      ∀ (W H : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1))),
      lowerOrderCLM (by omega : 1≤2) W∈wkp0SubmoduleOn →
      ((wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1≤2) H) :
        EuclideanSpace ℝ (Fin (m+1))→ℝ)
          =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] f) →
      ∀ mu : ℝ,0 < mu →
      ∀ (z : EuclideanSpace ℝ (Fin m)) (R : ℝ),0<R → R≤1/2 →
      Cscale*R≤ mu →
      let P := joinTangentialNormal (z,0)
      ball P (2*R)⊆K →
      a*mu≤‖smoothTangentDatumField f (Fin.last m) P‖ →
      (∀ i : Fin (m+1),∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        x∈ball P (2*R) →
          |wkpBaseCoordinateCLM (partialDerivCLM i (W+H)) x|≤ mu) →
      let Dom : Opens (EuclideanSpace ℝ (Fin (m+1))) :=
        ⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩
      ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x∈ball P R →
        kappa*mu≤‖chartGradientMap E x
          ((nativeH1NormalReferenceField Dom W H (Fin.last m)).val (baseIndex (m+1) 1) x)‖ ∧
        ‖chartGradientMap E x
          ((nativeH1NormalReferenceField Dom W H (Fin.last m)).val (baseIndex (m+1) 1) x)‖≤D*mu := by
  obtain ⟨k0,Cscale,hk0,hCscale,hRef⟩ :=
    exists_actual_large_datum_native_reference_annulus f hf K hK a ha
  obtain ⟨BR,hBR,hRange⟩ :=
    exists_actual_compact_chart_gradient_range E hE hEi K hK hKt
  obtain ⟨J0,J1,D0,kgeom,hJ0,hJ1,hD0,hkgeom,hGeom⟩ :=
    exists_actual_compact_chart_geometry E hE hEi K hK hKt
  let kappa := min (k0/BR) 1
  let D := max 1 (D0*(2*Real.sqrt ((m+1 : ℕ) : ℝ)))
  have hkappa : 0<kappa := lt_min (div_pos hk0 hBR) zero_lt_one
  have hD : 1≤D := le_max_left _ _
  have hkappaD : kappa≤D := (min_le_right _ _).trans hD
  refine ⟨kappa,D,Cscale,hkappa,hD,hkappaD,hCscale,?_⟩
  intro W H hW hH mu hmu z R hR hRhalf hscale P hBall hLarge hCap Dom
  have hPK : P∈K := hBall (mem_ball_self (by positivity : 0<2*R))
  have hBand := hRef W H hW hH mu hmu z R hR hRhalf hscale hPK hLarge hCap
  filter_upwards [hBand] with x hx hxR
  have hx2 : x∈ball P (2*R) :=
    ball_subset_ball (by linarith only [hR] : R≤2*R) hxR
  have hxK : x∈K := hBall hx2
  let Qx := (nativeH1NormalReferenceField Dom W H (Fin.last m)).val (baseIndex (m+1) 1) x
  have hCoord := hx hxR
  have hInverse : ‖Qx‖≤BR*‖chartGradientMap E x Qx‖ := hRange x hxK Qx
  have hLo0 : (k0/BR)*mu≤‖chartGradientMap E x Qx‖ := by
    have hMul : k0*mu ≤ BR*‖chartGradientMap E x Qx‖ := hCoord.1.trans hInverse
    have hh : (k0*mu)/BR ≤ ‖chartGradientMap E x Qx‖ :=
      (div_le_iff₀ hBR).mpr (by nlinarith only [hMul])
    convert! hh using 1 <;> ring
  have hM : ‖chartGradientMap E x‖≤D0 := by
    change ‖(fderiv ℝ (fun y => E y) (E.symm x)).adjoint‖≤D0
    rw [LinearIsometryEquiv.norm_map]
    exact (hGeom x hxK).2.2.1
  constructor
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hmu.le).trans hLo0
  · calc
      _ ≤ ‖chartGradientMap E x‖*‖Qx‖ := (chartGradientMap E x).le_opNorm Qx
      _ ≤ D0*((2*Real.sqrt ((m+1 : ℕ) : ℝ))*mu) :=
        mul_le_mul hM hCoord.2 (norm_nonneg _) hD0.le
      _ = (D0*(2*Real.sqrt ((m+1 : ℕ) : ℝ)))*mu := by ring
      _ ≤ D*mu := mul_le_mul_of_nonneg_right (le_max_right _ _) hmu.le

end WeightedCalderon.CriticalRegularity
