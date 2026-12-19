module

public import HomogeneousPointReadout

/-! A genuinely jointly smooth local inverse kernel on two separated
regular windows. It is the true smooth point readout of the reciprocal
family, applied to the canonically constructed smooth L2 evaluation
source. Reciprocity is a displayed generic integral identity here;
the actual weighted-window theorem supplies it downstream from the
proved Hilbert adjoints. No kernel or joint-regularity certificate is an
input. Dimension two and every real p>1 are retained.
New construction: Codex AI. -/

@[expose] public section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
noncomputable section

namespace WeightedCalderon.LinearizedLocal

open MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Sobolev Topology

variable {n : ℕ} [NeZero n]
variable (U V : Set (Space n)) (hU : IsOpen U) (hV : IsOpen V)
    (p c C δU δV N : ℝ) (hp : 1 < p) (hc : 0 < c) (hC : 0 ≤ C)
    (hδU : 0 < δU) (hδV : 0 < δV) (hN : 0 < N)
    (γ : Space n → ℝ) (a : Space n → Space n)
    (hγU : ContDiffOn ℝ (⊤ : ℕ∞) γ U) (haU : ContDiffOn ℝ (⊤ : ℕ∞) a U)
    (hγV : ContDiffOn ℝ (⊤ : ℕ∞) γ V) (haV : ContDiffOn ℝ (⊤ : ℕ∞) a V)
    (hloU : ∀ x ∈ U, c ≤ γ x) (hhiU : ∀ x ∈ U, γ x ≤ C)
    (haloU : ∀ x ∈ U, δU ≤ ‖a x‖) (hahiU : ∀ x ∈ U, ‖a x‖ ≤ N)
    (hloV : ∀ x ∈ V, c ≤ γ x) (hhiV : ∀ x ∈ V, γ x ≤ C)
    (haloV : ∀ x ∈ V, δV ≤ ‖a x‖) (hahiV : ∀ x ∈ V, ‖a x‖ ≤ N)
    (EU : DerivLp n 2 V →L[ℝ] H¹(U)) (EV : DerivLp n 2 U →L[ℝ] H¹(V))
    (hEU : ∀ G : DerivLp n 2 V, ∀ φ : TestFunctionOn n U,
      (∫ y, ⟪fluxDerivative p (γ y) (a y) (wkpGradientCLM (EU G) y),
        gradient φ.1.toFun y⟫_ℝ ∂SobolevSpace.domainMeasure n U) = 0)
    (hEV : ∀ F : DerivLp n 2 U, ∀ φ : TestFunctionOn n V,
      (∫ y, ⟪fluxDerivative p (γ y) (a y) (wkpGradientCLM (EV F) y),
        gradient φ.1.toFun y⟫_ℝ ∂SobolevSpace.domainMeasure n V) = 0)

local notation "PU" => familyPointReadout U hU p c C δU N hp hc hC hδU hN γ a
  hγU haU hloU hhiU haloU hahiU EU hEU
local notation "PV" => familyPointReadout V hV p c C δV N hp hc hC hδV hN γ a
  hγV haV hloV hhiV haloV hahiV EV hEV
local notation "SU" => familyEvaluationSource U hU p c C δU N hp hc hC hδU hN γ a
  hγU haU hloU hhiU haloU hahiU EU hEU
local notation "SV" => familyEvaluationSource V hV p c C δV N hp hc hC hδV hN γ a
  hγV haV hloV hhiV haloV hahiV EV hEV

 def sourceFamilyKernel (q : Space n × Space n) : ℝ := PU q.2 (SV q.1)

local notation "K" => sourceFamilyKernel U V hU hV p c C δU δV N hp hc hC hδU hδV hN
  γ a hγU haU hγV haV hloU hhiU haloU hahiU hloV hhiV haloV hahiV EU EV hEU hEV

 theorem sourceFamilyKernel_contDiffOn : ContDiffOn ℝ (⊤ : ℕ∞) K (V ×ˢ U) := by
  have hP : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : Space n × Space n => PU q.2) (V ×ˢ U) :=
    (contDiffOn_familyPointReadout U hU p c C δU N hp hc hC hδU hN γ a
      hγU haU hloU hhiU haloU hahiU EU hEU).comp contDiff_snd.contDiffOn (fun _ hq => hq.2)
  have hS : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : Space n × Space n => SV q.1) (V ×ˢ U) :=
    (contDiffOn_familyEvaluationSource V hV p c C δV N hp hc hC hδV hN γ a
      hγV haV hloV hhiV haloV hahiV EV hEV).comp contDiff_fst.contDiffOn (fun _ hq => hq.1)
  exact hP.clm_apply hS

 theorem sourceFamilyKernel_column_contDiffOn (x : Space n) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y => K (x,y)) U := by
  change ContDiffOn ℝ (⊤ : ℕ∞) (fun y => PU y (SV x)) U
  exact (contDiffOn_familyPointReadout U hU p c C δU N hp hc hC hδU hN γ a
    hγU haU hloU hhiU haloU hahiU EU hEU).clm_apply (contDiffOn_const (c := SV x))

 theorem sourceFamilyKernel_column_ae (x : Space n) :
    (fun y => K (x,y)) =ᵐ[SobolevSpace.domainMeasure n U]
      (wkpBaseCoordinateCLM (EU (SV x)) : Space n → ℝ) :=
  familyPointReadout_ae U hU p c C δU N hp hc hC hδU hN γ a
    hγU haU hloU hhiU haloU hahiU EU hEU (SV x)

variable (hrecip : ∀ (F : DerivLp n 2 U) (G : DerivLp n 2 V),
  (∫ y, G y * wkpBaseCoordinateCLM (EV F) y ∂SobolevSpace.domainMeasure n V) =
    ∫ y, F y * wkpBaseCoordinateCLM (EU G) y ∂SobolevSpace.domainMeasure n U)

include hrecip in
 theorem sourceFamilyKernel_integral (x : Space n) (hx : x ∈ V) (F : DerivLp n 2 U) :
    Integrable (fun y => K (x,y) * F y) (SobolevSpace.domainMeasure n U) ∧
      (∫ y, K (x,y) * F y ∂SobolevSpace.domainMeasure n U) = PV x F := by
  have hcol := sourceFamilyKernel_column_ae U V hU hV p c C δU δV N hp hc hC hδU hδV hN
    γ a hγU haU hγV haV hloU hhiU haloU hahiU hloV hhiV haloV hahiV EU EV hEU hEV x
  have heq : (fun y => K (x,y) * F y) =ᵐ[SobolevSpace.domainMeasure n U]
      fun y => F y * wkpBaseCoordinateCLM (EU (SV x)) y := by
    filter_upwards [hcol] with y hy
    rw [hy,mul_comm]
  refine ⟨((Lp.memLp F).integrable_mul (Lp.memLp (wkpBaseCoordinateCLM (EU (SV x))))).congr heq.symm,?_⟩
  calc
    _ = ∫ y, F y * wkpBaseCoordinateCLM (EU (SV x)) y
        ∂SobolevSpace.domainMeasure n U := integral_congr_ae heq
    _ = ∫ y, SV x y * wkpBaseCoordinateCLM (EV F) y
        ∂SobolevSpace.domainMeasure n V := (hrecip F (SV x)).symm
    _ = PV x F := (familyPointReadout_integral V hV p c C δV N hp hc hC hδV hN γ a
      hγV haV hloV hhiV haloV hahiV EV hEV x hx F).2

include hrecip in
 theorem sourceFamilyKernel_reciprocal (x y : Space n) (hx : x ∈ V) (hy : y ∈ U) :
    K (x,y) = PV x (SU y) := by
  calc
    K (x,y) = ∫ z, SU y z * wkpBaseCoordinateCLM (EU (SV x)) z
        ∂SobolevSpace.domainMeasure n U :=
      (familyPointReadout_integral U hU p c C δU N hp hc hC hδU hN γ a
        hγU haU hloU hhiU haloU hahiU EU hEU y hy (SV x)).2.symm
    _ = ∫ z, SV x z * wkpBaseCoordinateCLM (EV (SU y)) z
        ∂SobolevSpace.domainMeasure n V := (hrecip (SU y) (SV x)).symm
    _ = PV x (SU y) :=
      (familyPointReadout_integral V hV p c C δV N hp hc hC hδV hN γ a
        hγV haV hloV hhiV haloV hahiV EV hEV x hx (SU y)).2

include hrecip in
 theorem sourceFamilyKernel_row_ae (y : Space n) (hy : y ∈ U) :
    (fun x => K (x,y)) =ᵐ[SobolevSpace.domainMeasure n V]
      (wkpBaseCoordinateCLM (EV (SU y)) : Space n → ℝ) := by
  have hpv := familyPointReadout_ae V hV p c C δV N hp hc hC hδV hN γ a
    hγV haV hloV hhiV haloV hahiV EV hEV (SU y)
  filter_upwards [ae_restrict_mem hV.measurableSet,hpv] with x hx hxeq
  exact (sourceFamilyKernel_reciprocal U V hU hV p c C δU δV N hp hc hC hδU hδV hN
    γ a hγU haU hγV haV hloU hhiU haloU hahiU hloV hhiV haloV hahiV EU EV hEU hEV hrecip x y hx hy).trans hxeq

 theorem sourceFamilyKernel_column_PDE (x : Space n) :
    ∀ y ∈ U, (∑ i : Fin n, PDE.partialDeriv i
      (fun z => fluxDerivative p (γ z) (a z) (gradient (fun w => K (x,w)) z) i) y) = 0 :=
  classical_linearized_divergence_eq_zero_of_tested_tensor U hU p γ a hγU haU
    (fun y hy => norm_pos_iff.mp (lt_of_lt_of_le hδU (haloU y hy)))
    (EU (SV x)) (fun y => K (x,y))
    (sourceFamilyKernel_column_contDiffOn U V hU hV p c C δU δV N hp hc hC hδU hδV hN
      γ a hγU haU hγV haV hloU hhiU haloU hahiU hloV hhiV haloV hahiV EU EV hEU hEV x)
    (sourceFamilyKernel_column_ae U V hU hV p c C δU δV N hp hc hC hδU hδV hN
      γ a hγU haU hγV haV hloU hhiU haloU hahiU hloV hhiV haloV hahiV EU EV hEU hEV x) (hEU (SV x))

include hrecip in
 theorem sourceFamilyKernel_row_PDE (y : Space n) (hy : y ∈ U) :
    ∀ x ∈ V, (∑ i : Fin n, PDE.partialDeriv i
      (fun z => fluxDerivative p (γ z) (a z) (gradient (fun w => K (w,y)) z) i) x) = 0 := by
  have hrow : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => K (x,y)) V :=
    (sourceFamilyKernel_contDiffOn U V hU hV p c C δU δV N hp hc hC hδU hδV hN
      γ a hγU haU hγV haV hloU hhiU haloU hahiU hloV hhiV haloV hahiV EU EV hEU hEV).comp
        (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hx => ⟨hx,hy⟩)
  exact classical_linearized_divergence_eq_zero_of_tested_tensor V hV p γ a hγV haV
    (fun x hx => norm_pos_iff.mp (lt_of_lt_of_le hδV (haloV x hx)))
    (EV (SU y)) (fun x => K (x,y)) hrow
    (sourceFamilyKernel_row_ae U V hU hV p c C δU δV N hp hc hC hδU hδV hN
      γ a hγU haU hγV haV hloU hhiU haloU hahiU hloV hhiV haloV hahiV EU EV hEU hEV hrecip y hy) (hEV (SU y))

end WeightedCalderon.LinearizedLocal
end
