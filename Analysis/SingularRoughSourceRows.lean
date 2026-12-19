module

public import SingularRoughSourcePotential
public import PositiveKernelSourceIntegrability
public import SingularPointTestInverse
public import ShrinkingDJTests

/-! Actual singular rough-source row integrability on the ENTIRE actual
regular open region, outside a genuine volume-null set. A constructed
countable compact-interior cover glues the actual compact-window rows.
No integral at every rough-data pole or pole-row L2 estimate is claimed.
Author: Codex AI; adapts own checked superquadratic
countable-cover proof with actual singular rows and pinned measure APIs. -/

@[expose] public section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
noncomputable section

namespace WeightedCalderon.SingularSource
open EllipticPdes MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open scoped InnerProductSpace ENNReal Sobolev Topology

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
variable (D : SmoothBoundedDomain (m+1)) (hp : 1 < p) (hp2 : p < 2)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (haCont : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (R : Set (Space (m+1))) (hR : IsOpen R)
    (hRreg : R ⊆ (D.carrier : Set (Space (m+1))) ∩ {y | a y ≠ 0})
    (haR : ContDiffOn ℝ (⊤ : ℕ∞) a R)
local notation "Kern" => actualSingularGreenKernel D hp hp2 γ a hγ haCont R hR hRreg haR
local notation "point" => actualSingularSourcePointValue D hp hp2 γ a hγ haCont R hR hRreg haR
local notation "column" => actualSingularGreenColumnIntegral D hp hp2 γ a hγ haCont R hR hRreg haR
local notation "γregular" => smoothPositiveWeight_contDiffOn_regular D γ hγ R (hRreg.trans inter_subset_left)
local notation "noncritical" => (fun x hx => (hRreg hx).2)
local notation "forcing" => uniformTestForcing R hR p γ a γregular haR noncritical


local notation "globalGreen" => Kern
local notation "Ropen" => (⟨R,hR⟩ : TopologicalSpace.Opens (Space (m+1)))
local notation "reading" => actualSingularSmoothReading D hp hp2 γ a hγ haCont R hR hRreg haR
local notation "smooth" => actualSingularSmoothReading_smooth D hp hp2 γ a hγ haCont R hR hRreg haR

local notation "hRΩ" => hRreg.trans inter_subset_left

 theorem actualSingularGreenKernel_source_rows_integrable_ae
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ R)
    (F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (hFK : ∀ᵐ y ∂domainMeasure D.carrier, y ∉ K → F y = 0) :
    ∀ᵐ x ∂(volume : Measure (Space (m+1))).restrict R,
      Integrable (fun y => globalGreen (x,y) * F y) (domainMeasure D.carrier) := by
  classical
  have hcovering (q : R) :
      ∃ U : Set (Space (m+1)), IsOpen U ∧ (q : Space (m+1)) ∈ U ∧
        closure U ⊆ R ∧ IsCompact (closure U) := by
    obtain ⟨U,hU,hqU,hUR,hUc⟩ :=
      exists_open_between_and_isCompact_closure isCompact_singleton hR
        (singleton_subset_iff.mpr q.property)
    exact ⟨U,hU,hqU (mem_singleton q.val),hUR,hUc⟩
  choose U hU hqU hUR hUc using hcovering
  have hcov : R ⊆ ⋃ q : R, U q := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,hqU ⟨x,hx⟩⟩
  obtain ⟨s,hs,hscov⟩ :=
    (HereditarilyLindelofSpace.isLindelof R).elim_countable_subcover U hU hcov
  apply ae_restrict_of_ae_restrict_of_subset hscov
  apply (ae_restrict_biUnion_iff U hs
    (fun x => Integrable (fun y => globalGreen (x,y) * F y) (domainMeasure D.carrier))).mpr
  intro q _hq
  exact ae_restrict_of_ae_restrict_of_subset subset_closure
    (actualSingularGreenKernel_source_rows_integrable_on_compact_ae
      D hp hp2 γ a hγ haCont R hR hRreg haR
      K hK hKR F hFK (closure (U q)) (hUc q) (hUR q))

end WeightedCalderon.SingularSource
end
