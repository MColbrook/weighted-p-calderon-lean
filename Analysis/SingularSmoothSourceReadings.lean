module

public import SingularGreenCandidate
public import PhysicalSmoothRegularSet
public import RegularTestSources

/-! True smooth source readings for the global constrained singular
inverse on the entire actual regular set. Local numerical gradient bands
are constructed, then genuine PDEAtlas smooth representatives glue by
actual AE overlap uniqueness. No common lower gradient bound over the
whole regular set and no desired smooth-reading certificate is assumed.
The literal compact-source point map is linear and positive by the actual
global source operator and proved singular maximum principle.
New proof: Codex AI. -/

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
local notation "S0" => actualSingularSourceH1 D hp hp2 γ a hγ haCont
local notation "rsource" => regularTestSource D.carrier (⟨R,hR⟩ : TopologicalSpace.Opens (Space (m+1)))
  D.bounded (hRreg.trans inter_subset_left)

include hR hRreg haR

 theorem actualSingularSource_exists_smooth_on_regular
    (F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (f : Space (m+1) → ℝ) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f R)
    (hF : (F : Space (m+1) → ℝ) =ᵐ[SobolevSpace.domainMeasure (m+1) R] f) :
    ∃ v : Space (m+1) → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) v R ∧
      v =ᵐ[SobolevSpace.domainMeasure (m+1) R] (wkpBaseCoordinateCLM (S0 F) : Space (m+1) → ℝ) := by
  have hRΩ : R ⊆ (D.carrier : Set (Space (m+1))) := hRreg.trans inter_subset_left
  obtain ⟨c,C,N,hc,hC,hN,hγR,hlo,hhi,hahi⟩ :=
    singular_regular_background_bounds D γ a hγ haCont R hRΩ
  exact physical_source_smooth_on_regular (n := m+1) D.carrier R hR hRΩ p c C N hp hc hC hN γ a
    hγR haR hlo hhi (fun x hx => (hRreg hx).2) hahi F f hf hF (S0 F)
    (fun ψ hs => (actualSingularSource_smoothTest D hp hp2 γ a hγ haCont F ψ
      (fun x hx => (hRreg (hs hx)).2)).2.2)

 theorem actualSingularSmoothReading_exists (φ : SmoothTest (⟨R,hR⟩ : TopologicalSpace.Opens (Space (m+1)))) :
    ∃ v : Space (m+1) → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) v R ∧
      v =ᵐ[SobolevSpace.domainMeasure (m+1) R] (wkpBaseCoordinateCLM (S0 (rsource φ)) : Space (m+1) → ℝ) := by
  exact actualSingularSource_exists_smooth_on_regular D hp hp2 γ a hγ haCont R hR hRreg haR
    (rsource φ) φ φ.contDiff.contDiffOn
    (ae_mono (domainMeasure_le (hRreg.trans inter_subset_left))
      (regularTestSource_ae D.carrier ⟨R,hR⟩ D.bounded (hRreg.trans inter_subset_left) φ))

 def actualSingularSmoothReading (φ : SmoothTest (⟨R,hR⟩ : TopologicalSpace.Opens (Space (m+1)))) : Space (m+1) → ℝ :=
  (actualSingularSmoothReading_exists D hp hp2 γ a hγ haCont R hR hRreg haR φ).choose

 theorem actualSingularSmoothReading_smooth (φ : SmoothTest (⟨R,hR⟩ : TopologicalSpace.Opens (Space (m+1)))) :
    ContDiffOn ℝ (⊤ : ℕ∞) (actualSingularSmoothReading D hp hp2 γ a hγ haCont R hR hRreg haR φ) R :=
  (actualSingularSmoothReading_exists D hp hp2 γ a hγ haCont R hR hRreg haR φ).choose_spec.1

 theorem actualSingularSmoothReading_ae (φ : SmoothTest (⟨R,hR⟩ : TopologicalSpace.Opens (Space (m+1)))) :
    actualSingularSmoothReading D hp hp2 γ a hγ haCont R hR hRreg haR φ
      =ᵐ[SobolevSpace.domainMeasure (m+1) R] (wkpBaseCoordinateCLM (S0 (rsource φ)) : Space (m+1) → ℝ) :=
  (actualSingularSmoothReading_exists D hp hp2 γ a hγ haCont R hR hRreg haR φ).choose_spec.2

local notation "reading" => actualSingularSmoothReading D hp hp2 γ a hγ haCont R hR hRreg haR
local notation "smooth" => actualSingularSmoothReading_smooth D hp hp2 γ a hγ haCont R hR hRreg haR
local notation "representative" => actualSingularSmoothReading_ae D hp hp2 γ a hγ haCont R hR hRreg haR

 def actualSingularSourcePointValue (q : Space (m+1)) (hq : q ∈ R) :
    SmoothTest (⟨R,hR⟩ : TopologicalSpace.Opens (Space (m+1))) →ₗ[ℝ] ℝ where
  toFun φ := reading φ q
  map_add' φ ψ := by
    have hAlg : wkpBaseCoordinateCLM (S0 (rsource (φ+ψ))) =
        wkpBaseCoordinateCLM (S0 (rsource φ)) + wkpBaseCoordinateCLM (S0 (rsource ψ)) := by rw [map_add,map_add,map_add]
    have heq : reading (φ+ψ) =ᵐ[SobolevSpace.domainMeasure (m+1) R] fun x => reading φ x + reading ψ x := by
      have hs := representative (φ+ψ)
      rw [hAlg] at hs
      filter_upwards [hs,representative φ,representative ψ,
        ae_mono (domainMeasure_le (hRreg.trans inter_subset_left))
          (Lp.coeFn_add (wkpBaseCoordinateCLM (S0 (rsource φ))) (wkpBaseCoordinateCLM (S0 (rsource ψ))))]
        with x hx hφ hψ hc
      exact hx.trans (hc.trans (congrArg₂ (·+·) hφ.symm hψ.symm))
    exact Measure.eqOn_open_of_ae_eq heq hR (smooth (φ+ψ)).continuousOn
      ((smooth φ).continuousOn.add (smooth ψ).continuousOn) hq
  map_smul' t φ := by
    have hAlg : wkpBaseCoordinateCLM (S0 (rsource (t • φ))) = t • wkpBaseCoordinateCLM (S0 (rsource φ)) := by
      rw [map_smul,map_smul,map_smul]
    have heq : reading (t • φ) =ᵐ[SobolevSpace.domainMeasure (m+1) R] fun x => t • reading φ x := by
      have hs := representative (t • φ)
      rw [hAlg] at hs
      filter_upwards [hs,representative φ,
        ae_mono (domainMeasure_le (hRreg.trans inter_subset_left))
          (Lp.coeFn_smul t (wkpBaseCoordinateCLM (S0 (rsource φ))))] with x hx hφ hc
      exact hx.trans (hc.trans (congrArg (fun z : ℝ => t • z) hφ.symm))
    exact Measure.eqOn_open_of_ae_eq heq hR (smooth (t • φ)).continuousOn
      ((continuousOn_const : ContinuousOn (fun _ : Space (m+1) => t) R).smul (smooth φ).continuousOn) hq

 theorem actualSingularSourcePointValue_nonnegative (q : Space (m+1)) (hq : q ∈ R)
    (φ : SmoothTest (⟨R,hR⟩ : TopologicalSpace.Opens (Space (m+1)))) (hφ : ∀ x ∈ R, 0 ≤ φ x) :
    0 ≤ actualSingularSourcePointValue D hp hp2 γ a hγ haCont R hR hRreg haR q hq φ := by
  have hF : ∀ᵐ x ∂domainMeasure D.carrier, 0 ≤ rsource φ x := by
    filter_upwards [regularTestSource_ae D.carrier ⟨R,hR⟩ D.bounded (hRreg.trans inter_subset_left) φ] with x hx
    rw [hx]
    by_cases hxR : x ∈ R
    · exact hφ x hxR
    · rw [image_eq_zero_of_notMem_tsupport (fun hs => hxR (φ.tsupport_subset hs))]
  have hpos := actualSingularSourceH1_nonnegative D hp hp2 γ a hγ haCont (rsource φ) hF
  have hr : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) R, 0 ≤ reading φ x := by
    filter_upwards [representative φ,ae_mono (domainMeasure_le (hRreg.trans inter_subset_left)) hpos] with x hx hz
    exact hx.symm ▸ hz
  exact continuous_nonnegative_of_ae R hR (reading φ) (smooth φ).continuousOn hr q hq

end WeightedCalderon.SingularSource
end
