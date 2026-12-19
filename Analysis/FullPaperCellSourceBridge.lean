module
public import production_contract_full.CellVocabulary
public import CellTransport
public import CellBasis
public import CellRange
/-! Exact explicit phase/profile/cell/source identifications.
Actual inverse phase uniqueness, native derivatives, moment/transport proofs
retain the Wolff/Salo--Zhong/Colbrook and Mathlib source attribution.
New concrete statement bridge: Codex AI. -/
@[expose] public noncomputable section
namespace PalomarPaper
open MeasureTheory Set
open scoped ContDiff ENNReal Interval
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem profilePeriod_eq_native (p : ℝ) :
    profilePeriod p = WeightedCalderon.Profile.profilePeriod p := rfl

theorem inverseProfilePhase_eq_native (p : ℝ) (hp : 1<p) :
    inverseProfilePhase p = WeightedCalderon.Profile.chi p hp := by
  funext s
  apply (WeightedCalderon.Profile.phase_strictAnti p hp).injective
  rw [WeightedCalderon.Profile.phase_chi]
  exact Function.rightInverse_invFun (WeightedCalderon.Profile.phase_surjective p hp) s

theorem profileRadius_eq_native (p : ℝ) (hp : 1<p) :
    profileRadius p = WeightedCalderon.Profile.phaseRadius p hp := by
  funext s
  simp only [profileRadius,WeightedCalderon.Profile.phaseRadius,
    WeightedCalderon.Profile.radius,inverseProfilePhase_eq_native p hp]

theorem wolffWave_eq_native (p : ℝ) (hp : 1<p) :
    wolffWave p = WeightedCalderon.Profile.wave p hp := by
  funext s
  simp only [wolffWave,WeightedCalderon.Profile.wave,profileRadius_eq_native p hp,
    inverseProfilePhase_eq_native p hp]

theorem wolffSlope_eq_native (p : ℝ) (hp : 1<p) :
    wolffSlope p = WeightedCalderon.Profile.waveSlope p hp := by
  funext s
  simp only [wolffSlope,WeightedCalderon.Profile.waveSlope,profileRadius_eq_native p hp,
    inverseProfilePhase_eq_native p hp]

theorem profileD_eq_native (p : ℝ) (hp : 1<p) :
    profileD p = WeightedCalderon.Profile.waveD p hp := by
  funext s
  simp only [profileD,WeightedCalderon.Profile.waveD,wolffWave_eq_native p hp,
    wolffSlope_eq_native p hp]

theorem cellWeight_eq_native (p : ℝ) (hp : 1<p) :
    cellWeight p = WeightedCalderon.Profile.cellWeight p hp := by
  funext s
  simp only [cellWeight,WeightedCalderon.Profile.cellWeight,profileRadius_eq_native p hp]

theorem cellB11_eq_native (p : ℝ) (hp : 1<p) :
    cellB11 p = WeightedCalderon.Profile.cellB11 p hp := by
  funext s
  simp only [cellB11,WeightedCalderon.Profile.cellB11,profileRadius_eq_native p hp,
    wolffWave_eq_native p hp,wolffSlope_eq_native p hp]

theorem cellB12_eq_native (p : ℝ) (hp : 1<p) :
    cellB12 p = WeightedCalderon.Profile.cellB12 p hp := by
  funext s
  simp only [cellB12,WeightedCalderon.Profile.cellB12,profileRadius_eq_native p hp,
    wolffWave_eq_native p hp,wolffSlope_eq_native p hp]

theorem cellB22_eq_native (p : ℝ) (hp : 1<p) :
    cellB22 p = WeightedCalderon.Profile.cellB22 p hp := by
  funext s
  simp only [cellB22,WeightedCalderon.Profile.cellB22,profileRadius_eq_native p hp,
    profileD_eq_native p hp]

theorem cellOperator_eq_native (p : ℝ) (hp : 1<p) :
    cellOperator p = WeightedCalderon.Profile.cellOperator p hp := by
  funext v s
  simp only [cellOperator,WeightedCalderon.Profile.cellOperator,cellB11_eq_native p hp,
    cellB12_eq_native p hp,cellB22_eq_native p hp]

theorem cellMomentAmplitude_eq_native (p : ℝ) (hp : 1<p) :
    cellMomentAmplitude p = WeightedCalderon.Profile.cellMomentAmplitude p hp := by
  funext F
  simp only [cellMomentAmplitude,WeightedCalderon.Profile.cellMomentAmplitude,
    profilePeriod_eq_native,cellWeight_eq_native p hp,wolffWave_eq_native p hp]

theorem cellMomentPhase_eq_native (p : ℝ) (hp : 1<p) :
    cellMomentPhase p = WeightedCalderon.Profile.cellMomentPhase p hp := by
  funext F
  simp only [cellMomentPhase,WeightedCalderon.Profile.cellMomentPhase,
    profilePeriod_eq_native,cellWeight_eq_native p hp,wolffSlope_eq_native p hp]

theorem transportAction_eq_native (p : ℝ) :
    transportAction p = WeightedCalderon.Profile.transportAction p := rfl

theorem transportResidual_eq_native (p : ℝ) (hp : 1<p) :
    transportResidual p = WeightedCalderon.Profile.transportResidual p hp := by
  funext F e1 e2 t1 t2 s
  simp only [transportResidual,WeightedCalderon.Profile.transportResidual,
    transportAction_eq_native,cellB11_eq_native p hp,cellB12_eq_native p hp,
    cellB22_eq_native p hp,wolffWave_eq_native p hp,wolffSlope_eq_native p hp]

theorem coordinatePartial_eq_native {n : ℕ} (i : Fin n) (f : Space n → ℝ) :
    coordinatePartial i f = WeightedCalderon.Profile.coordinateDerivative i f := by
  funext x
  simp only [coordinatePartial,WeightedCalderon.Profile.coordinateDerivative,
    EuclideanSpace.basisFun_apply]

theorem transportFamily_eq_native {n : ℕ} (p : ℝ) (hp : 1<p) (a b : Fin n) :
    transportFamily p a b = WeightedCalderon.Profile.transportFamily p hp a b := by
  funext F ell theta z
  simp only [transportFamily,WeightedCalderon.Profile.transportFamily,
    transportResidual_eq_native p hp,coordinatePartial_eq_native]

theorem complexSlowField_eq_native {n : ℕ} (ell theta : Space n → ℝ) :
    complexSlowField ell theta = WeightedCalderon.Profile.complexSlowField ell theta := rfl

theorem coordinateDbar_eq_native {n : ℕ} (a b : Fin n) (f : Space n → ℂ) :
    coordinateDbar a b f =
      WeightedCalderon.CR.dbar (EuclideanSpace.basisFun (Fin n) ℝ a)
        (EuclideanSpace.basisFun (Fin n) ℝ b) f := by
  funext x
  simp only [coordinateDbar,coordinatePartial,WeightedCalderon.CR.dbar,
    EuclideanSpace.basisFun_apply]

theorem isCellTransportFamily_iff_native {n : ℕ} (p : ℝ) (hp : 1<p)
    (U : Set (Space n)) (a b : Fin n)
    (F : Space n × ℝ → ℝ) (ell theta : Space n → ℝ) (v : Space n × ℝ → ℝ) :
    IsCellTransportFamily p U a b F ell theta v ↔
      WeightedCalderon.Profile.IsCellTransportFamily p hp U a b F ell theta v := by
  simp only [IsCellTransportFamily,WeightedCalderon.Profile.IsCellTransportFamily,
    profilePeriod_eq_native,cellOperator_eq_native p hp,transportFamily_eq_native p hp]

theorem isNormalizedCellFamily_iff_native {n : ℕ} (p : ℝ) (hp : 1<p)
    (U : Set (Space n)) (F v : Space n × ℝ → ℝ) :
    IsNormalizedCellFamily p U F v ↔
      WeightedCalderon.Profile.IsNormalizedCellFamily p hp U F v := by
  simp only [IsNormalizedCellFamily,WeightedCalderon.Profile.IsNormalizedCellFamily,
    profilePeriod_eq_native,cellOperator_eq_native p hp,
    cellMomentAmplitude_eq_native p hp,cellMomentPhase_eq_native p hp]

theorem hasCompactSlowSupport_iff_native {n : ℕ} (v : Space n × ℝ → ℝ) :
    HasCompactSlowSupport v ↔ WeightedCalderon.Profile.HasCompactSlowSupport v := Iff.rfl

theorem cell_periodic_kernel
    (p : ℝ) (hp : 1 < p) (v : ℝ → ℝ) (hv : ContDiff ℝ ∞ v) :
    ((∀ s, cellOperator p v s = 0) ↔
      ∃ α β : ℝ, ∀ s, v s = α * wolffWave p s + β * wolffSlope p s) ∧
    ((∀ s, cellOperator p v s = 0) →
      Function.Periodic v (profilePeriod p)) := by
  simpa only [cellOperator_eq_native p hp,wolffWave_eq_native p hp,
    wolffSlope_eq_native p hp,profilePeriod_eq_native] using!
    And.intro
      (WeightedCalderon.Profile.cell_kernel_iff_span p hp v hv)
      (WeightedCalderon.Profile.cell_homogeneous_periodic p hp v hv)

theorem cell_periodic_range
    (p : ℝ) (hp : 1 < p) (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (hFp : Function.Periodic F (profilePeriod p)) :
    (∃ v : ℝ → ℝ, ContDiff ℝ ∞ v ∧
      Function.Periodic v (profilePeriod p) ∧
      ∀ s, cellOperator p v s = F s) ↔
      cellMomentAmplitude p F = 0 ∧ cellMomentPhase p F = 0 := by
  simpa only [cellOperator_eq_native p hp,cellMomentAmplitude_eq_native p hp,
    cellMomentPhase_eq_native p hp,profilePeriod_eq_native] using!
    WeightedCalderon.Profile.cell_range_iff_moments p hp F hF hFp

theorem cell_transport_complex_equivalence
    {n : ℕ} (p : ℝ) (hp : 1 < p)
    (U : Set (Space (n+2))) (hU : IsOpen U)
    (F : Space (n+2) × ℝ → ℝ) (ell theta : Space (n+2) → ℝ)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set ℝ)))
    (hFp : ∀ x ∈ U, Function.Periodic (fun s => F (x,s)) (profilePeriod p))
    (hell : ContDiffOn ℝ ∞ ell U) (htheta : ContDiffOn ℝ ∞ theta U) :
    (∃ v : Space (n+2) × ℝ → ℝ,
      IsCellTransportFamily p U 0 1 F ell theta v) ↔
      ∀ x ∈ U,
        coordinateDbar 0 1 (complexSlowField ell theta) x =
        -((cellMomentAmplitude p (fun s => F (x,s)) : ℂ) +
          Complex.I * (cellMomentPhase p (fun s => F (x,s)) : ℂ)) /
            (Real.pi * p : ℂ) := by
  simpa only [isCellTransportFamily_iff_native p hp,coordinateDbar_eq_native,
    complexSlowField_eq_native,cellMomentAmplitude_eq_native p hp,
    cellMomentPhase_eq_native p hp,WeightedCalderon.Profile.cellCRForcing_eq_source] using!
    WeightedCalderon.Profile.cell_transport_family_iff_complex_CR
      p hp U hU 0 1 F ell theta hF hFp hell htheta

theorem cell_transport_normalized_unique
    {n : ℕ} (p : ℝ) (hp : 1 < p)
    (U : Set (Space (n+2))) (hU : IsOpen U)
    (F : Space (n+2) × ℝ → ℝ) (ell theta : Space (n+2) → ℝ)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set ℝ)))
    (hFp : ∀ x ∈ U, Function.Periodic (fun s => F (x,s)) (profilePeriod p))
    (hell : ContDiffOn ℝ ∞ ell U) (htheta : ContDiffOn ℝ ∞ theta U) :
    ((∃ v : Space (n+2) × ℝ → ℝ,
        IsNormalizedCellFamily p U
          (fun z => -transportFamily p 0 1 F ell theta z) v) ↔
      ∀ x ∈ U,
        coordinateDbar 0 1 (complexSlowField ell theta) x =
        -((cellMomentAmplitude p (fun s => F (x,s)) : ℂ) +
          Complex.I * (cellMomentPhase p (fun s => F (x,s)) : ℂ)) /
            (Real.pi * p : ℂ)) ∧
      ∀ (v w : Space (n+2) × ℝ → ℝ),
        IsNormalizedCellFamily p U
          (fun z => -transportFamily p 0 1 F ell theta z) v →
        IsNormalizedCellFamily p U
          (fun z => -transportFamily p 0 1 F ell theta z) w →
        EqOn v w (U ×ˢ (univ : Set ℝ)) := by
  have hiff :=
    (WeightedCalderon.Profile.normalized_transport_family_iff_CR
      p hp U hU 0 1 F ell theta hF hFp hell htheta).trans
      ((WeightedCalderon.Profile.cell_transport_family_iff_CR
        p hp U hU 0 1 F ell theta hF hFp hell htheta).symm.trans
        (WeightedCalderon.Profile.cell_transport_family_iff_complex_CR
          p hp U hU 0 1 F ell theta hF hFp hell htheta))
  constructor
  · simpa only [isNormalizedCellFamily_iff_native p hp,transportFamily_eq_native p hp,
      coordinateDbar_eq_native,complexSlowField_eq_native,
      cellMomentAmplitude_eq_native p hp,cellMomentPhase_eq_native p hp,
      WeightedCalderon.Profile.cellCRForcing_eq_source] using hiff
  · intro v w hv hw
    apply WeightedCalderon.Profile.normalized_transport_family_unique
      p hp U hU 0 1 F ell theta v w
    · simpa only [isNormalizedCellFamily_iff_native p hp,
        transportFamily_eq_native p hp] using hv
    · simpa only [isNormalizedCellFamily_iff_native p hp,
        transportFamily_eq_native p hp] using hw

theorem cell_transport_local_triple
    {n : ℕ} (p : ℝ) (hp : 1 < p)
    (K U : Set (Space (n+2))) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (F : Space (n+2) × ℝ → ℝ)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set ℝ)))
    (hFp : ∀ x ∈ U, Function.Periodic (fun s => F (x,s)) (profilePeriod p)) :
    ∃ (ell theta : Space (n+2) → ℝ) (v : Space (n+2) × ℝ → ℝ)
      (V : Set (Space (n+2))),
      ContDiff ℝ ∞ ell ∧ ContDiff ℝ ∞ theta ∧
      HasCompactSupport ell ∧ HasCompactSupport theta ∧
      ContDiff ℝ ∞ v ∧ HasCompactSlowSupport v ∧
      (∀ x, Function.Periodic (fun s => v (x,s)) (profilePeriod p)) ∧
      IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧
      IsNormalizedCellFamily p V
        (fun z => -transportFamily p 0 1 F ell theta z) v := by
  simpa only [hasCompactSlowSupport_iff_native,isNormalizedCellFamily_iff_native p hp,
    transportFamily_eq_native p hp,profilePeriod_eq_native] using!
    WeightedCalderon.Profile.exists_compact_global_cell_transport_triple
      p hp K U hK hU hKU 0 1 (by exact Fin.zero_ne_one) F hF hFp

end PalomarPaper
