module

public import SmoothSourceCoherence

/-! Addition and scalar multiplication of actual continuous source
readings follow from the physical operator's true linearity and actual
Sobolev representative uniqueness. No bounded point evaluation on all
L2 data, which would fail at high-dimensional poles, is assumed.
New proof: Codex AI. -/

@[expose] public section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace WeightedCalderon.GreenSource
open MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Sobolev Topology

variable {n : ℕ}

 theorem source_continuous_readings_add
    (Ω : Set (Space n)) (hΩ : IsOpen Ω) (S : DerivLp n 2 Ω →L[ℝ] H¹(Ω))
    (F H : DerivLp n 2 Ω) (f g h : Space n → ℝ)
    (hf : ContinuousOn f Ω) (hg : ContinuousOn g Ω) (hh : ContinuousOn h Ω)
    (hF : f =ᵐ[SobolevSpace.domainMeasure n Ω] (wkpBaseCoordinateCLM (S F) : Space n → ℝ))
    (hH : g =ᵐ[SobolevSpace.domainMeasure n Ω] (wkpBaseCoordinateCLM (S H) : Space n → ℝ))
    (hSum : h =ᵐ[SobolevSpace.domainMeasure n Ω] (wkpBaseCoordinateCLM (S (F+H)) : Space n → ℝ)) :
    EqOn h (fun x => f x + g x) Ω := by
  have hAlg : wkpBaseCoordinateCLM (S (F+H)) =
      wkpBaseCoordinateCLM (S F) + wkpBaseCoordinateCLM (S H) := by rw [map_add,map_add]
  rw [hAlg] at hSum
  have heq : h =ᵐ[SobolevSpace.domainMeasure n Ω] fun x => f x + g x := by
    filter_upwards [hSum,Lp.coeFn_add (wkpBaseCoordinateCLM (S F)) (wkpBaseCoordinateCLM (S H)),hF,hH]
      with x hs hc hx hy
    rw [hs,hc]
    change wkpBaseCoordinateCLM (S F) x + wkpBaseCoordinateCLM (S H) x = f x + g x
    rw [← hx,← hy]
  exact Measure.eqOn_open_of_ae_eq heq hΩ hh (hf.add hg)

 theorem source_continuous_readings_smul
    (Ω : Set (Space n)) (hΩ : IsOpen Ω) (S : DerivLp n 2 Ω →L[ℝ] H¹(Ω))
    (t : ℝ) (F : DerivLp n 2 Ω) (f h : Space n → ℝ)
    (hf : ContinuousOn f Ω) (hh : ContinuousOn h Ω)
    (hF : f =ᵐ[SobolevSpace.domainMeasure n Ω] (wkpBaseCoordinateCLM (S F) : Space n → ℝ))
    (hSmul : h =ᵐ[SobolevSpace.domainMeasure n Ω] (wkpBaseCoordinateCLM (S (t • F)) : Space n → ℝ)) :
    EqOn h (fun x => t • f x) Ω := by
  have hAlg : wkpBaseCoordinateCLM (S (t • F)) = t • wkpBaseCoordinateCLM (S F) := by rw [map_smul,map_smul]
  rw [hAlg] at hSmul
  have heq : h =ᵐ[SobolevSpace.domainMeasure n Ω] fun x => t • f x := by
    filter_upwards [hSmul,Lp.coeFn_smul t (wkpBaseCoordinateCLM (S F)),hF] with x hs hc hx
    rw [hs,hc]
    change t • wkpBaseCoordinateCLM (S F) x = t • f x
    rw [← hx]
  exact Measure.eqOn_open_of_ae_eq heq hΩ hh ((continuousOn_const : ContinuousOn (fun _ : Space n => t) Ω).smul hf)

end WeightedCalderon.GreenSource
end
