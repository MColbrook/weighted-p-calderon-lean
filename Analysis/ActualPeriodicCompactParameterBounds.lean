module
public import PeriodicBounds
/-! Actual uniform bounds on a compact slow set, a closed small-parameter
strip and the ENTIRE periodic fast axis. Bounds precede all parameters.
This reorders the proved PeriodicBounds compact/period theorem; no bound
certificate is an input. Codex AI, with original attribution retained. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PeriodicBounds
open Set
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem exists_actual_uniform_fast_phase_bound_on_compact_strip
    {X F : Type*} [TopologicalSpace X] [NormedAddCommGroup F]
    (K : Set X) (hK : IsCompact K) (T : ℝ) (hT : 0<T) (R : ℝ)
    (f : (X×ℝ)×ℝ→F) (hf : Continuous f)
    (hPeriodic : ∀ h y s,f ((y,s+T),h)=f ((y,s),h)) :
    ∃ C : ℝ,0≤C ∧ ∀ h : ℝ,|h|≤R → ∀ y∈K,∀ s : ℝ,‖f ((y,s),h)‖≤C := by
  let g : (X×ℝ)×ℝ→F := fun q => f ((q.1.1,q.2),q.1.2)
  have hg : Continuous g :=
    hf.comp ((continuous_fst.fst.prodMk continuous_snd).prodMk continuous_fst.snd)
  obtain ⟨C,hC,hBound⟩ := exists_norm_bound_global
    (K×ˢIcc (-R) R) (hK.prod isCompact_Icc) T hT g hg
    (fun q _ s => hPeriodic q.2 q.1 s)
  refine ⟨C,hC,?_⟩
  intro h hh y hy s
  exact hBound (y,h) ⟨hy,abs_le.mp hh⟩ s

end WeightedCalderon.PeriodicBounds
end
