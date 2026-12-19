module
public import ActualLocalContinuousScalarDivergenceForcing
public import ActualFlatHolderScalarContinuousExtension
import Mathlib.Tactic
/-! Actual scalar-to-divergence reduction from ONLY the original local
Holder source. Real Tietze extension and a genuine normal primitive
construct the compact L2 forcing; source readings, exponent and every
supported H10 test equation are retained. Codex AI.
Mathlib/PDEAtlas proofs and reviewed project primitive lemmas reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨Nat.succ_pos m⟩
local notation "E" => EuclideanSpace ℝ (Fin (m+1))

theorem exists_actual_flat_holder_scalar_divergence_forcing
    (P : E) (hP : P∈HalfSpace.boundary (m+1)) {R : ℝ} (hR : 0<R)
    (f : E→ℝ) {K γ : ℝ≥0} (hγ0 : 0<γ) (hγ1 : γ≤1)
    (hHolder : HolderOnWith K γ f (nativeClosedUpperBall P (4*R)))
    (f0 : DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (hf0 : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x∈ball P R → f0 x=f x) :
    ∃ (F : DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
      (Fread : E→ℝ) (C : ℝ≥0),
      (F : E→ℝ) =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] Fread ∧
      HolderOnWith C γ Fread (nativeClosedUpperBall P (R/4)) ∧
      ∀ V : H10SpaceOn (m+1) (HalfSpace.upper (m+1)),
        (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
          x∉ball P (R/4) → baseCoordCLM V x=0) →
        ⟪F,derivCoordCLM (PDE.Common.lastIndex (n := m+1)) V⟫_ℝ=
          ⟪f0,baseCoordCLM V⟫_ℝ := by
  obtain ⟨fext,hExt,hRead⟩ :=
    exists_actual_continuous_extension_of_flat_holder_scalar P hR f hγ0 hHolder
  have hR1 : 0<R/4 := by positivity
  have hRoom (x : E) (hx : x∈nativeClosedUpperBall P (4*(R/4))) :
      x∈{x : E | 0≤x (PDE.Common.lastIndex (n := m+1))} ∩
        closedBall P (2*R) := by
    refine ⟨hx.1,?_⟩
    have hd : dist x P<4*(R/4) := hx.2
    change dist x P≤2*R
    linarith only [hd,hR]
  have hOrigRoom (x : E) (hx : x∈nativeClosedUpperBall P (4*(R/4))) :
      x∈nativeClosedUpperBall P (4*R) := by
    refine ⟨hx.1,?_⟩
    have hd : dist x P<4*(R/4) := hx.2
    change dist x P<4*R
    linarith only [hd,hR]
  have hExtHolder : HolderOnWith K γ fext
      (nativeClosedUpperBall P (4*(R/4))) := by
    apply actual_holderOnWith_of_norm_distance_bound
    intro x hx y hy
    have hh := hHolder.dist_le (hOrigRoom x hx) (hOrigRoom y hy)
    simpa only [hRead (hRoom x hx),hRead (hRoom y hy),dist_eq_norm] using hh
  have hUpper : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x∈HalfSpace.upper (m+1) :=
    ae_restrict_mem (HalfSpace.isOpen_upper (m+1)).measurableSet
  have hLocalRead : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      x∈ball P (R/4) → f0 x=fext x := by
    filter_upwards [hf0,hUpper] with x hfx hxU hx
    have hd : dist x P<R/4 := hx
    have hxR : x∈ball P R := by
      change dist x P<R
      linarith only [hd,hR]
    have hxT : x∈{x : E | 0≤x (PDE.Common.lastIndex (n := m+1))} ∩
        closedBall P (2*R) := by
      refine ⟨?_,?_⟩
      · change 0≤x (PDE.Common.lastIndex (n := m+1))
        have hu : 0<x (PDE.Common.lastIndex (n := m+1)) := hxU
        exact hu.le
      · change dist x P≤2*R
        linarith only [hd,hR]
    exact (hfx hxR).trans (hRead hxT).symm
  exact exists_actual_local_continuous_scalar_divergence_forcing
    P hP hR1 fext hExt hγ1 hExtHolder f0 hLocalRead

end WeightedCalderon.CriticalRegularity
