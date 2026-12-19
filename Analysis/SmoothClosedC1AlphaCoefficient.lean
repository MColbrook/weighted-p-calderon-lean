module
public import ClosedHolderFirstJetTopology
public import CompactCoefficientGradientBounds

/-! The smooth strictly positive coefficient class INSIDE the literal closed
C1,alpha first-jet norm metric. A point is a scalar/gradient closure reading
with a genuine ambient smooth-positive representative and exact ACTUAL gradient
identity. Thus outside-domain representatives are immaterial, as for a weight
on the closed domain. No continuously selected ambient extension, common
support, higher jet or Banach completeness is assumed. The actual value and
gradient sup-norm projections are proved continuous from the literal sum norm.
Codex AI; Mathlib metric/Holder and attributed actual
smooth-gradient/compact closure proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set
open WeightedCalderon.WeakProblem
open scoped ContDiff NNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

instance actualSmoothDomainClosureCompactSpace {n : ℕ} (D : SmoothBoundedDomain n) :
    CompactSpace (closure (D.carrier : Set (Space n))) :=
  isCompact_iff_compactSpace.mp D.bounded.isCompact_closure

def SmoothClosedC1AlphaWeight {n : ℕ} (D : SmoothBoundedDomain n) (a : ℝ≥0) :=
  {j : ClosedHolderFirstJet
      (S := closure (D.carrier : Set (Space n))) (E := Space n) a //
    ∃ γ : Space n → ℝ,SmoothPositiveWeight D.carrier γ ∧
      (∀ y : closure (D.carrier : Set (Space n)),j.1.1 y=γ y) ∧
      (∀ y : closure (D.carrier : Set (Space n)),j.1.2 y=gradient γ y)}

instance smoothClosedC1AlphaWeightMetricSpace {n : ℕ}
    (D : SmoothBoundedDomain n) (a : ℝ≥0) :
    MetricSpace (SmoothClosedC1AlphaWeight D a) :=
  inferInstanceAs (MetricSpace {j : ClosedHolderFirstJet
    (S := closure (D.carrier : Set (Space n))) (E := Space n) a //
    ∃ γ : Space n → ℝ,SmoothPositiveWeight D.carrier γ ∧
      (∀ y : closure (D.carrier : Set (Space n)),j.1.1 y=γ y) ∧
      (∀ y : closure (D.carrier : Set (Space n)),j.1.2 y=gradient γ y)})

def smoothClosedC1AlphaWeightRepresentative {n : ℕ}
    {D : SmoothBoundedDomain n} {a : ℝ≥0} (w : SmoothClosedC1AlphaWeight D a) :
    Space n → ℝ := Classical.choose w.2

theorem smoothClosedC1AlphaWeightRepresentative_spec {n : ℕ}
    {D : SmoothBoundedDomain n} {a : ℝ≥0} (w : SmoothClosedC1AlphaWeight D a) :
    SmoothPositiveWeight D.carrier (smoothClosedC1AlphaWeightRepresentative w) ∧
      (∀ y : closure (D.carrier : Set (Space n)),
        w.1.1.1 y=smoothClosedC1AlphaWeightRepresentative w y) ∧
      (∀ y : closure (D.carrier : Set (Space n)),
        w.1.1.2 y=gradient (smoothClosedC1AlphaWeightRepresentative w) y) :=
  Classical.choose_spec w.2

theorem smoothClosedC1AlphaWeight_distance_eq_actual_norm {n : ℕ}
    {D : SmoothBoundedDomain n} {a : ℝ≥0} (u v : SmoothClosedC1AlphaWeight D a) :
    dist u v=‖u.1.1.1-v.1.1.1‖+‖u.1.1.2-v.1.1.2‖+
      (nnHolderNorm a (fun y => u.1.1.2 y-v.1.1.2 y) : ℝ) := rfl

theorem smoothClosedC1AlphaWeight_value_projection_continuous {n : ℕ}
    (D : SmoothBoundedDomain n) (a : ℝ≥0) :
    Continuous (fun w : SmoothClosedC1AlphaWeight D a =>
      smoothWeightClosureMap D (smoothClosedC1AlphaWeightRepresentative w)
        (smoothClosedC1AlphaWeightRepresentative_spec w).1) := by
  have he : (fun w : SmoothClosedC1AlphaWeight D a =>
      smoothWeightClosureMap D (smoothClosedC1AlphaWeightRepresentative w)
        (smoothClosedC1AlphaWeightRepresentative_spec w).1)=fun w => w.1.1.1 := by
    funext w
    apply ContinuousMap.ext
    intro y
    exact ((smoothClosedC1AlphaWeightRepresentative_spec w).2.1 y).symm
  rw [he]
  exact (closedHolderFirstJet_value_lipschitz a).continuous.comp continuous_subtype_val

theorem smoothClosedC1AlphaWeight_gradient_projection_continuous {n : ℕ}
    (D : SmoothBoundedDomain n) (a : ℝ≥0) :
    Continuous (fun w : SmoothClosedC1AlphaWeight D a => w.1.1.2) :=
  (closedHolderFirstJet_gradient_lipschitz a).continuous.comp continuous_subtype_val

theorem smooth_positive_weight_actual_gradient_continuous_on_closure {n : ℕ}
    (D : SmoothBoundedDomain n) (γ : Space n → ℝ)
    (hγ : SmoothPositiveWeight D.carrier γ) :
    ContinuousOn (gradient γ) (closure (D.carrier : Set (Space n))) := by
  obtain ⟨O,hcl,hs⟩ := hγ.1
  exact (NonlinearRegularity.gradient_contDiffOn_infty
    (O : Set (Space n)) O.isOpen γ hs).continuousOn.mono hcl

def SmoothClosedC1AlphaWeight.ofAmbient {n : ℕ}
    (D : SmoothBoundedDomain n) (a : ℝ≥0) (γ : Space n → ℝ)
    (hγ : SmoothPositiveWeight D.carrier γ)
    (hHolder : MemHolder a (fun y : closure (D.carrier : Set (Space n)) => gradient γ y)) :
    SmoothClosedC1AlphaWeight D a :=
  ⟨⟨(smoothWeightClosureMap D γ hγ,
    ⟨fun y => gradient γ y,
      (smooth_positive_weight_actual_gradient_continuous_on_closure D γ hγ).restrict⟩),
    hHolder⟩,γ,hγ,(fun _ => rfl),(fun _ => rfl)⟩

end WeightedCalderon.CriticalRegularity
