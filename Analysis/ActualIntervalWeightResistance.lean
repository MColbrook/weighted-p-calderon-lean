module
public import ActualIntervalScalarCalculus
public import SourceExtension
/-! Smooth positive ORIGINAL interval weights have a genuine smooth logarithmic
representative without extra extension or coefficient certificates.
The resistance is exactly the manuscript's integral. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.OneDimensional
open Set MeasureTheory
open WeightedCalderon.WeakProblem
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def originalResistance (p : ℝ) (gamma : Space 1 → ℝ) (a b : ℝ) : ℝ :=
  ∫ t in a..b, (gamma (point t))^(-1/(p-1))

theorem exists_interval_smooth_log (a b : ℝ) (hab : a<b)
    (gamma : Space 1 → ℝ)
    (hgamma : SmoothPositiveWeight (intervalDomain a b hab).carrier gamma) :
    ∃ c : ℝ → ℝ, ContDiff ℝ ∞ c ∧
      ∀ t∈Icc a b, Real.exp (c t)=gamma (point t) := by
  let D := intervalDomain a b hab
  obtain ⟨W,hKW,hW⟩ := hgamma.1
  let O : Set (Space 1) := (W : Set (Space 1)) ∩ gamma ⁻¹' Ioi 0
  have hO : IsOpen O :=
    hW.continuousOn.isOpen_inter_preimage W.isOpen isOpen_Ioi
  have hKO : closure (D.carrier : Set (Space 1))⊆O := by
    intro x hx
    exact ⟨hKW hx,hgamma.2 x hx⟩
  obtain ⟨z,V,hz,_,_,hV,hKV,_,hzEq,_,_⟩ :=
    Extension.exists_compact_log_extension
      (closure (D.carrier : Set (Space 1))) O D.bounded.isCompact_closure
      hO hKO gamma (hW.mono inter_subset_left) (fun x hx => hx.2)
  refine ⟨fun t => z (point t),hz.comp point_contDiff,?_⟩
  intro t ht
  exact hzEq (point t) (hKV ((closure_intervalDomain a b hab (point t)).mpr ht))

theorem resistance_eq_original_of_interval_log
    (p : ℝ) (gamma : Space 1 → ℝ) (c : ℝ → ℝ) (a b : ℝ) (hab : a<b)
    (hc : ∀ t∈Icc a b,Real.exp (c t)=gamma (point t)) :
    resistance p c a b=originalResistance p gamma a b := by
  rw [resistance_eq_original_integral]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le hab.le] at ht
  change (Real.exp (c t))^(-1/(p-1))=(gamma (point t))^(-1/(p-1))
  rw [hc t ht]

theorem originalResistance_pos (p : ℝ) (a b : ℝ) (hab : a<b)
    (gamma : Space 1 → ℝ)
    (hgamma : SmoothPositiveWeight (intervalDomain a b hab).carrier gamma) :
    0<originalResistance p gamma a b := by
  obtain ⟨c,hc,he⟩ := exists_interval_smooth_log a b hab gamma hgamma
  rw [← resistance_eq_original_of_interval_log p gamma c a b hab he]
  exact resistance_pos p c hc a b hab

end WeightedCalderon.OneDimensional
end
